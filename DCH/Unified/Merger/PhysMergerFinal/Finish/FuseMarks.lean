module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMarkSource
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCertificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


variable {I J : Inputs} {K : Finset Point} {name : Name} {τ : Params} {v : Loc}

theorem bracketed (st : Chord.State x root g) (b : Bool) :
    ∀ᶠ t in levels, ∀ c ∈ x.cuts b, ∃ l z, Bracket (x.lane b) c l z ∧
      ∀ v ∈ x.lane b, v.shortcut = some c.addr ↔
        (v.eval t).1 ∈ Set.Ioo (l.eval t).1 (z.eval t).1 := by
  simpa only [List.mem_toFinset] using
    (Filter.eventually_all_finset (x.cuts b).toFinset).mpr (by
      intro c mc
      obtain ⟨l,z,br,_⟩ := st.guards b c (List.mem_toFinset.mp mc)
      exact br.run.mono fun _ h => ⟨l,z,br,h.2⟩)

theorem chord_height (legal : J.Legal) (m : Tracked x J τ b)
    (mc : c ∈ x.cuts b) (mv : v ∈ x.lane b)
    (br : Bracket (x.lane b) c l r)
    (hit : v.shortcut = some c.addr ↔
        (v.eval τ).1 ∈ Set.Ioo (l.eval τ).1 (r.eval τ).1)
    (ends : c.left.point ∈ (x.lane b).map Loc.point ∧ c.right.point ∈ (x.lane b).map Loc.point) :
    v.shortcut = some c.addr ↔ ∃ k, c.symbolic.evalOption τ = some k ∧
      k.height (v.eval τ).1 < (v.eval τ).2 := by
  let k : Shortcut := ⟨c.left.eval τ,c.right.eval τ,m.valid _ mc⟩
  have ev : c.symbolic.evalOption τ = some k :=
    SymbolicCreate.SymShortcut.evalOption_eq_some rfl rfl
  have upper (p : Loc) (mp : p ∈ x.lane b) : p.eval τ ∈ upperVertices (J.side b).toFinset := by
    rw [←mem_upperChain,←legal.side_canonical,←m.source]
    exact List.mem_map_of_mem mp
  have left : l.eval τ = k.left := by change l.eval τ = c.left.eval τ;rw [Loc.eval,br.leftTip ends.1];rfl
  have right : r.eval τ = k.right := by change r.eval τ = c.right.eval τ;rw [Loc.eval,br.rightTip ends.2];rfl
  rw [hit,left,right,←Cuts.height (k:=k) (left ▸ upper l br.left) (right ▸ upper r br.right) (upper v mv)]
  exact ⟨fun h => ⟨_,ev,h⟩,fun ⟨_,e,h⟩ => Option.some.inj (e.symm.trans ev) ▸ h⟩

theorem InheritedMarks.marks (same : InheritedMarks x dst)
    (a : Relabeled x dst) (st : Chord.State dst root g)
    (old : BareLogical x I K name)
    (geo : ∀ᶠ t in levels, ∀ b, Tracked dst (painted t I K) t b) :
    DisjointCoreBack.Marks dst := by
  refine ⟨st.marks,?_,?_,?_⟩
  · filter_upwards [geo,old.geometry,bracketed st false,bracketed st true]
      with τ facts info west east b v mv c mc
    rcases same b v mv c mc with ⟨w,mw,u,mu,p,l,r,hit⟩|ends
    · have sym : c.symbolic = u.symbolic := by simp [Cut.symbolic,l,r]
      rw [hit,sym,(info.2.1.directions b).owners w mw u mu,Loc.eval,p]
      rfl
    cases b
    · obtain ⟨l,r,br,run⟩ := west _ mc
      exact chord_height info.1.legal (facts false) mc mv br (run v mv) ends
    obtain ⟨l,r,br,run⟩ := east _ mc
    exact chord_height info.1.legal (facts true) mc mv br (run v mv) ends
  · intro b c mc
    obtain ⟨l,r,br,_⟩ := st.guards b c mc
    exact ⟨_,_,br⟩
  intro b c mc
  obtain ⟨l,r,br,_⟩ := st.guards b c mc
  rcases same b l br.left c mc with ⟨_,_,u,m,_,left,right,_⟩|ends
  · obtain ⟨_,cert⟩ := old.cert.exists
    rw [←left,←right]
    exact (cert.directions b).cutPool _ m
  rw [a.lane,List.map_map] at ends
  change c.left.point ∈ (x.lane b).map Loc.point ∧ c.right.point ∈ (x.lane b).map Loc.point at ends
  rw [old.sources] at ends
  exact ⟨wellFormedTag_of_mem_activePool (CutList.active_source (Finset.Subset.refl _) ends.1),
    wellFormedTag_of_mem_activePool (CutList.active_source (Finset.Subset.refl _) ends.2)⟩

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
