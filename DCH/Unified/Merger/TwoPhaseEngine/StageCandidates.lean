module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateBank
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

/-- Fusion and source-tree lifetimes with overlaid caches. No cut row
is required to have a null endpoint pin on either lane. -/
theorem stageCandidates_runs (a : Slab τ scan) (plan : a.window.Plan 125)
    {start : State} {base : Heap} {rel : _ → SiteData → Prop} {zs : List SiteData}
    (stack : CoalescingStack (fun j band => Pinned.Ready j base scan.data (!b) τ band)
      base rel start.heap (saved start (arg 3)) plan.raw.reverse zs plan.core.blocks.reverse)
    (zero : saved start (arg 9) = .nil) (empty : saved start (cell 31) = .nil)
    (legal : J.Legal) {j : PointerBridgeSearch.Links} (path : Tagged base (scan.data.lane b) j)
    (src : (scan.data.lane b).map Loc.point = source J G b)
    (regs : Fin R_win → Word) (nil : regs (win 8) = .nil) :
    let bs := interiorBands plan.raw
    let n := plan.core.blocks.length
    let volume := reverseSize ((painted τ J G).side b).toFinset bs
    let peak := start.size + candidateSpace bs n + C_col_space*(1+volume)
    let input := Banks.store start.reg (scratch regs) start.heap
    ∃ (t : State) (y : WideState), ∃ g ys k, let final := Banks.store t.reg y.reg t.heap
      (stageCandidates b).Runs input final k peak ∧ SweepAudit (stageCandidates b) input final k peak ∧
      y.reg headReg = .nil ∧ t.reg (port 0) = front (ys.reverse.map SiteData.addr) ∧
      saved t (arg 3) = .nil ∧ saved t (arg 9) = .nil ∧
      Retained base .nil g (saved t (cell 31)) zs.reverse ∧
      (∀ z ∈ ys.reverse, ReverseTree (!b) t.heap z ∧ saved t (arg 1) = z.flags ∧
        saved t (arg 4) = {z with closed := false}.flags) ∧
      Pushed (!b) g .nil t.heap ys ∧ Worklist t.heap ys.reverse ∧
      plan.core.blocks.Forall₂ (CandidateModels (!b) τ) ys ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      (∀ i, i ∈ t.heap ↔ i ∈ base ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
      k + archiveReserve ys ≤ 386*plan.raw.length + candidateCost bs n +
        22*n + bandRate*(n+volume) + 33 := by
  intro bs n volume peak input
  obtain ⟨v,g,d,one,_,split,tape,ret,_⟩ := Pinned.pack_all stack zero empty
  rw [List.reverse_reverse] at tape
  obtain ⟨t,ys,k,two,_,out,models,head,nil',save,ends,_,pay⟩ := Pinned.fuse_with_ends tape split
  have first : (packAndFuse (!b)).Runs start t _ (start.size + capacity ys) :=
    (Routine.seq_runs (port 27) one two).mono le_rfl (by have := one.output_size;omega)
  obtain ⟨y,run,hp,last⟩ := Pinned.from_fusion tape ret.rows.1 path (a.chains b).order
    legal src out models ends head regs nil (fun _ => .nil)
  have call := stage_runs (b:=b) first run hp
  obtain ⟨pos,blank,zro,rows,flags⟩ := out.phaseTwo head nil'
  have packed := (save.trans (preserved_candidates (!b) t)) (cell 31) (by unfold Protected;decide)
  rw [←packed] at ret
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
  refine ⟨candidates (!b) t,y,g,ys,_,go,sweep_audit go,last,pos,blank,zro,ret,flags,
    out,rows,models,fun z m => (ret.rows.2.2 z m).mono out.contains,?_,?_⟩
  · intro i
    change i ∈ t.heap ↔ _
    rw [out.domain,(ret.lookup i).1,List.map_reverse,List.mem_reverse,or_assoc]
    tauto
  have bill : buildCost ys = candidateCost bs n := cost
  have len : ys.length = n := models.length_eq.symm
  simp only [work,vol,List.length_reverse,len]
  omega

end Second

end DCH.Unified.Merger.TwoPhaseEngine
