module
public import DCH.Unified.Merger.TwoPhaseEngine.SecondWindows
public import DCH.Unified.Merger.TwoPhaseEngine.SecondHandoff
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open MergerBands ColumnRay Fusion CertRefine TaggedLane ArchiveWindow
namespace Second

def sourceWindows (b : Bool) := handoff (packAndFuse (!b))

/-- Complete lifetime of the temporary source trees on the actual fused
worklist. This accounts for building and releasing each tree separately
from the ray work on the opposite lane. -/
theorem sourceWindows_runs (a : Slab τ scan) (plan : a.window.Plan 125)
    {start : State} {base : Heap} {rel : _ → SiteData → Prop} {zs : List SiteData}
    (stack : CoalescingStack (fun j band => j.Valid base scan.data (!b) τ band)
      base rel start.heap (saved start (arg 3)) plan.raw.reverse zs plan.core.blocks.reverse)
    (zero : saved start (arg 9) = .nil) (empty : saved start (cell 31) = .nil)
    (legal : J.Legal) {j : PointerBridgeSearch.Links} (path : Tagged base (scan.data.lane b) j)
    (src : (scan.data.lane b).map Loc.point = source J G b)
    (regs : Fin R_win → Word) (nil : regs (win 8) = .nil) :
    let bs := interiorBands plan.raw
    let n := plan.core.blocks.length
    let volume := reverseSize ((painted τ J G).side b).toFinset bs
    let peak := start.size + candidateSpace bs n + C_col_space*(1+volume)
    let input := Banks.store regs start.reg start.heap
    ∃ t g ys k, (sourceWindows b).Runs input t k peak ∧ WideAudit (sourceWindows b) input t k peak ∧
      t.reg headReg = .nil ∧
      Pushed (!b) g .nil t.heap ys ∧ Worklist t.heap ys.reverse ∧
      plan.core.blocks.Forall₂ (CandidateModels (!b) τ) ys ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      (∀ i, i ∈ t.heap ↔ i ∈ base ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
      k + archiveReserve ys ≤ 386*plan.raw.length + candidateCost bs n +
        22*n + bandRate*(n+volume) + 17 := by
  intro bs n volume peak input
  obtain ⟨v,g,d,one,_,split,tape,ret,_⟩ := packAll_coalescing stack zero empty
  rw [List.reverse_reverse] at tape
  obtain ⟨t,ys,k,two,_,out,models,head,_,_,ends,pay⟩ := fuse_with_ends tape split
  have first : (packAndFuse (!b)).Runs start t _ (start.size + capacity ys) :=
    (Routine.seq_runs (port 27) one two).mono le_rfl (by have := one.output_size;omega)
  obtain ⟨y,run,hp,last⟩ := from_fusion tape ret.rows.1 path (a.chains b).order
    legal src out models ends head regs nil
  have call := handoff_runs first run
  obtain ⟨space,cost⟩ := candidate_charge plan.core models
  have vol : (ys.reverse.map (fun z => z.inner.length)).sum = volume := by
    rw [List.map_reverse,List.sum_reverse];exact candidates_volume plan.core models
  have widthBound := (width_le ys.reverse).trans_eq vol
  have cap : capacity ys = candidateSpace bs n := space
  have maxPeak : max (start.size+capacity ys) (bandPeak t.heap (width ys.reverse)) ≤ peak := by
    have bound : t.heap.keys.card ≤ start.size + capacity ys := first.output_size
    have lim := Nat.mul_le_mul_left C_col_space (Nat.add_le_add_left widthBound 1)
    unfold bandPeak peak
    omega
  have go := call.mono le_rfl maxPeak
  refine ⟨y,g,ys,_,go,wide_audit go,last,by rw [hp];exact out,?_,models,?_,?_,?_⟩
  · rw [hp];simpa using out.rows.2 [] trivial rfl
  · rw [hp];exact fun z m => (ret.rows.2.2 z m).mono out.contains
  · intro i
    rw [hp,out.domain,(ret.lookup i).1,List.map_reverse,List.mem_reverse,or_assoc]
    tauto
  have bill : buildCost ys = candidateCost bs n := cost
  have len : ys.length = n := models.length_eq.symm
  simp only [work,vol,List.length_reverse,len]
  omega

end Second

end DCH.Unified.Merger.TwoPhaseEngine
