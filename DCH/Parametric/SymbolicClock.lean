module

public import DCH.Parametric.SymbolicTrace

/-! The mixed symbolic work is the actual comparison program's clock,
plus the measured original primary and the cost of streaming the
tagged reports. The latter sums linearly in the emitted line volume. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.SymbolicTrace
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}
  {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}

theorem account (r : SymbolicTrace s idx ps d sc cs w elapsed prim) :
    w+11*(s.outer.store.views s.outer.valid).length ≤
      prim+(ExecSymbolic hp point tag j (Sentinels.Symbolic.empty hp) sc).time+
        27*(cs.map (SecondaryCall.volume tag)).sum+16*ps.length+7*d := by
  induction r with
  | start => rfl
  | @add s idx ps d sc cs w elapsed b prev p big room fresh tk ih =>
    let f := s.outer
    let z := f.add p big room fresh
    let before := (f.store.views f.valid).length
    let after_ := (z.after.store.views z.after.valid).length
    let vol := (cs.map (SecondaryCall.volume tag)).sum
    let raw := ExecSymbolic hp point tag j
    let first := (f.store.add hs (degree j) (rankBudget j) p).time
    have ⟨bal,split⟩ := add_slots f p big room fresh
    change fanins z.data.joins+after_=before+1+z.data.joins.length at bal
    change 2*z.data.joins.length≤fanins z.data.joins at split
    obtain ⟨de,extra⟩ := z.data.emit_ok tag
    change (z.data.emit tag).time≤27*z.data.volume+3*fanins z.data.joins+5*z.data.joins.length+4 at extra
    have run := (symbolic_append hp point tag j (Sentinels.Symbolic.empty hp) sc (z.data.symbolic tag)).2
    rw [prev.index] at run
    change (raw _ (sc++_)).time=(raw _ sc).time+(raw idx _).time at run
    change w+11*before≤b+(raw _ sc).time+27*vol+16*ps.length+7*d at ih
    change w+(first+((z.data.emit tag).time+(raw idx (z.data.emit tag).ret).time+1))+11*after_≤
      b+first+(raw _ (sc++z.data.symbolic tag)).time+27*((cs++z.data.calls tag).map _).sum+16*(ps++[p]).length+7*d
    rw [de,run,List.map_append,List.sum_append,(z.data.measures tag).2.1,List.length_append]
    change _≤b+first+((raw _ sc).time+(raw idx (z.data.symbolic tag)).time)+27*(vol+z.data.volume)+16*(ps.length+1)+7*d
    omega
  | @erase s idx ps d sc cs w elapsed b prev i c loc alive big mon ih =>
    let f := s.outer
    let z := f.erase i c loc alive big mon
    let before := (f.store.views f.valid).length
    let vol := (cs.map (SecondaryCall.volume tag)).sum
    let raw := ExecSymbolic hp point tag j
    let first := (f.store.remove hs (rankBudget j) f.epoch.valid.2.2 i).time
    have same : (z.after.store.views z.after.valid).length=before := by
      change (z.after.epoch.head.ranks.flatten.map _).length=(f.epoch.head.ranks.flatten.map _).length
      simp only [List.length_map,z.ranks]
    obtain ⟨de,extra⟩ := z.data.emit_ok tag
    have run := (symbolic_append hp point tag j (Sentinels.Symbolic.empty hp) sc (z.data.symbolic tag)).2
    rw [prev.index] at run
    change (raw _ (sc++_)).time=(raw _ sc).time+(raw idx _).time at run
    change w+11*before≤b+(raw _ sc).time+27*vol+16*ps.length+7*d at ih
    change w+(first+((z.data.emit tag).time+(raw idx (z.data.emit tag).ret).time+1))+11*(z.after.store.views z.after.valid).length≤
      b+first+(raw _ (sc++z.data.symbolic tag)).time+27*((cs++z.data.calls tag).map _).sum+16*ps.length+7*(d+1)
    rw [de,run,same,List.map_append,List.sum_append,(z.data.measures tag).2.1]
    change _≤b+first+((raw _ sc).time+(raw idx (z.data.symbolic tag)).time)+27*(vol+z.data.volume)+16*ps.length+7*(d+1)
    omega

theorem work (r : SymbolicTrace s idx ps d sc cs w elapsed prim) :
    w≤prim+(ExecSymbolic hp point tag j (Sentinels.Symbolic.empty hp) sc).time+27*(cs.map (SecondaryCall.volume tag)).sum+16*ps.length+7*d :=
  (Nat.le_add_right ..).trans r.account

theorem volume (r : SymbolicTrace s idx ps d sc cs w elapsed prim) :
    (cs.map (SecondaryCall.volume tag)).sum≤56*ps.length*rankBudget j := r.plain.volume.1.linear

theorem calls (r : SymbolicTrace s idx ps d sc cs w elapsed prim) :
    cs.length≤2*(ps.length+d) := (Nat.le_add_right ..).trans r.plain.call_count

end DCH.Parametric.Outer.Catalog.SymbolicTrace
