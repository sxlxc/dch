module

public import DCH.Parametric.SymbolicAddresses
public import DCH.Parametric.SeparatedEpoch

/-! Extending the online directory requires no replay. This proof
reinterprets all earlier symbolic operations with unchanged physical
state, symbolic arithmetic, and running time under its larger directory. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean Sentinels.Symbolic.Support
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point next : ℕ→Point} {tag tag' : Point→ℕ} {j : ℕ}

theorem SymbolicTrace.reticket {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) (S : Set Point) (K : Set ℕ)
    (sub : (↑ps.toFinset : Set Point)⊆S) (same : ∀ p∈S,tag p=tag' p ∧ tag p∈K) (decode : ∀ i∈K,point i=next i) :
    Sentinels.Symbolic.Support.mutable S K idx ∧
    ∃ (t : Dynamic hs A hp next tag' j) (cs' : List SecondaryCall) (tm : ℕ), t.outer=s.outer ∧ SymbolicTrace t idx ps d sc cs' w tm prim := by
  have ex (p) (m : p∈S) : Sentinels.Symbolic.powers tag p=Sentinels.Symbolic.powers tag' p := by
    simp only [Sentinels.Symbolic.powers,(same p m).1]
  induction r with
  | start base => exact ⟨empty_scope hp S K,_,[],0,rfl,.start base⟩
  | @add s idx ps d sc cs w tm prim prior p big room fresh tk ih =>
    have old (q) (m : q∈ps.toFinset) : q∈(ps++[p]).toFinset := List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp m))
    have current (q) (m : q∈Insert.insert p s.outer.epoch.lines) : q∈S := by
      apply sub;rcases Finset.mem_insert.mp m with rfl|m
      · simp
      · exact old _ (prior.plain.live m)
    have pm := current p (Finset.mem_insert_self ..)
    have named := same p pm
    have tk' : next (tag' p)=p := by rw [←named.1,←decode _ named.2,tk]
    obtain ⟨ok,t,calls,time,fields,pre⟩ := ih (fun _ m => sub (old _ m))
    let z := s.outer.add p big room fresh
    obtain ⟨eq,ids⟩ := s.outer.add_addressed p big room fresh (fun q m => same q (current q m))
    have runs := running hp ex decode same j idx ok (z.data.symbolic tag) (fun a m =>
      ⟨ids a m,source_scope (s.outer.add_source p big room fresh tag a m) current⟩)
    have op : z.data.execute hp point tag j idx=z.data.execute hp next tag' j idx := by
      have e := z.data.emit_tags tag tag' eq
      simp only [Added.execute,←e,(z.data.emit_ok tag).1,ExecSymbolic,runs.1]
    have later : Sentinels.Symbolic.Support.mutable S K (z.data.execute hp point tag j idx).ret := by
      simpa only [Added.execute,(z.data.emit_ok tag).1,ExecSymbolic] using runs.2
    refine ⟨later,?_⟩
    cases s with | mk f tab paid valid =>
      cases t with | mk f' tab' paid' valid' =>
        dsimp only at fields;subst f'
        let after_ : Dynamic hs A hp next tag' j := ⟨f,tab',paid',valid'⟩
        have step := SymbolicTrace.add pre p big room fresh tk'
        refine ⟨(after_.insert p big room fresh tk').ret,calls++z.data.calls tag',time+(after_.insert p big room fresh tk').time,rfl,?_⟩
        change SymbolicTrace _ (z.data.execute hp point tag j idx).ret _ _ (sc++z.data.symbolic tag) _ (w+(_+(z.data.execute hp point tag j idx).time)) _ _
        change z.data.symbolic tag=z.data.symbolic tag' at eq
        rw [op,eq];exact step
  | @erase s idx ps d sc cs w tm prim prior i c loc alive big mon ih =>
    have current (q) (m : q∈s.outer.epoch.lines) : q∈S := sub (prior.plain.live m)
    obtain ⟨ok,t,calls,time,fields,pre⟩ := ih sub
    let z := s.outer.erase i c loc alive big mon
    obtain ⟨eq,ids⟩ := s.outer.erase_addressed i c loc alive big mon (fun q m => same q (current q m))
    have runs := running hp ex decode same j idx ok (z.data.symbolic tag) (fun a m =>
      ⟨ids a m,source_scope (s.outer.erase_source i c loc alive big mon tag a m) current⟩)
    have op : z.data.execute hp point tag j idx=z.data.execute hp next tag' j idx := by
      have e := z.data.emit_tags tag tag' eq
      simp only [Removed.execute,←e,(z.data.emit_ok tag).1,ExecSymbolic,runs.1]
    have later : Sentinels.Symbolic.Support.mutable S K (z.data.execute hp point tag j idx).ret := by
      simpa only [Removed.execute,(z.data.emit_ok tag).1,ExecSymbolic] using runs.2
    refine ⟨later,?_⟩
    cases s with | mk f tab paid valid =>
      cases t with | mk f' tab' paid' valid' =>
        dsimp only at fields;subst f'
        let after_ : Dynamic hs A hp next tag' j := ⟨f,tab',paid',valid'⟩
        have step := SymbolicTrace.erase pre i c loc alive big mon
        refine ⟨(after_.erase i c loc alive big mon).ret,calls++z.data.calls tag',time+(after_.erase i c loc alive big mon).time,rfl,?_⟩
        change SymbolicTrace _ (z.data.execute hp point tag j idx).ret _ _ (sc++z.data.symbolic tag) _ (w+(_+(z.data.execute hp point tag j idx).time)) _ _
        change z.data.symbolic tag=z.data.symbolic tag' at eq
        rw [op,eq];exact step

end DCH.Parametric.Outer.Catalog
