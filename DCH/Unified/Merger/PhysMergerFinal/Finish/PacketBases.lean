module
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Work
import Mathlib.Tactic

/-! Base pointers on the edited lane come from the supplied packet or the retained pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name)
open scoped Classical
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {D : Directory}
  {job : Start.Work root I J K G u b flip p xs h f src out}

theorem packet_bases (actual : Start.Built job) (_edit : PerturbedEdit I K b p xs J G flip)
    (prior : AtView D root I K u k h job.x p)
    (pkt : Supplied D f (src.reg (Start.reg 1)) flip xs) :
    ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt := by
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,_,_,guard,_,_⟩ := edited.audit
  cases flip
  · apply guard.packetBases rfl D
    have eq : (Entry.loaded src.base).reg (SpineFront.arg 1) = src.reg (Start.reg 1) := by
      simp +decide [Entry.loaded,Store.put]; rfl
    change Supplied D f ((Entry.loaded src.base).reg (SpineFront.arg 1)) false xs
    rw [eq];exact pkt
  intro v mv i mi
  obtain ⟨_,_,post,change⟩ := guard.slab
  rw [SpineFront.guardChange,ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,eq,_⟩ := change
  rw [eq] at mv
  obtain rfl := List.mem_singleton.mp mv
  obtain ⟨_,_,_,_,_,old,_⟩ := prior.canonical.choose_spec.1
  exact (old.realBase _ (inAll (anchor_lane post.near
    (show job.a.pivot ∈ [job.lo,job.a.pivot,job.hi] by simp))) i mi).2

end DCH.Unified.Merger.PhysMergerFinal.Finish
