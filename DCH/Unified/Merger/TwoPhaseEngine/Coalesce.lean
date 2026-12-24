module
public import DCH.Unified.Merger.TwoPhaseEngine.Plan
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

open Fusion ArchiveWindow Cleanup

theorem related {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (al : List.Forall₂ R as bs) {y : β} (mem : y ∈ bs) : ∃ x ∈ as, R x y := by
  induction al with
  | nil => contradiction
  | @cons x z xs zs head _ ih =>
    rcases List.mem_cons.mp mem with rfl|hit
    · exact ⟨x,List.mem_cons_self,head⟩
    obtain ⟨w,m,h⟩ := ih hit
    exact ⟨w,List.mem_cons_of_mem _ m,h⟩

/-- The coalescer operates on the raw stack. It does not consume an
opening witness for historical reversed bands. Candidate trees have
polarity b because the forward stack uses polarity !b. -/
theorem Slab.coalesce (a : Slab τ scan) (plan : a.window.Plan 125)
    {start : State} {base : Heap} {rel : _ → SiteData → Prop} {zs : List SiteData}
    (stack : CoalescingStack (fun j band => j.Valid base scan.data (!b) τ band)
      base rel start.heap (saved start (arg 3)) plan.raw.reverse zs plan.core.blocks.reverse)
    (zero : saved start (arg 9) = .nil) (empty : saved start (cell 31) = .nil) :
    let bs := interiorBands plan.raw
    let n := plan.core.blocks.length
    ∃ t g ys k, (packAndFuse (!b)).Runs start t k (start.size + candidateSpace bs n) ∧
      Hardware.Audited (packAndFuse (!b)) start t k (start.size + candidateSpace bs n) ∧
      Retained base .nil g (saved t (cell 31)) zs.reverse ∧
      (∀ i, i ∈ t.heap ↔ i ∈ base ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys) ∧
      (∀ z ∈ zs.reverse, Clean t.heap z) ∧
      (bs.filter isForward).Forall₂ rel zs.reverse ∧
      plan.core.blocks.Forall₂ (CandidateModels (!b) τ) ys ∧
      zs.length + ys.length = bs.length ∧
      Worklist t.heap ys.reverse ∧ (∀ y ∈ ys, y.polarity = b ∧ HasBracket t.heap y) ∧
      plan.traversal + plan.publication + k + archiveReserve ys + 388*plan.bank ≤
        388*a.window.oldPotential 125 + 511384*xs.length + 4500000 + candidateCost bs n := by
  intro bs n
  obtain ⟨t,g,ys,k,run,aud,ret,out,dom,clean,fw,_,bw,head,nil,_,pay⟩ :=
    packAndFuse_coalescing stack zero empty
  rw [List.reverse_reverse] at fw
  rw [List.length_reverse] at pay
  have aligned := List.forall₂_reverse_iff.mp bw
  obtain ⟨space,cost⟩ := candidate_charge plan.core aligned
  rw [space] at run aud
  rw [cost] at pay
  have rows := out.phaseTwo head nil
  refine ⟨t,g,ys,k,run,aud,ret,dom,clean,fw,aligned,?_,rows.2.2.2.1,?_,?_⟩
  · have count := opposite_count plan.core
    rw [fw.length_eq,aligned.length_eq,List.length_reverse] at count
    exact count
  · intro y m
    obtain ⟨_,_,model⟩ := related aligned m
    exact ⟨by simpa using model.2.2.2.2.1,out.brackets y m⟩
  have budget := plan.with_packing (a.aligned.length_eq.trans_le (a.small.trans (by decide)))
  have size : a.window.view.fresh.length = xs.length := by
    change a.view.fresh.length = _
    rw [a.fresh];simp [packet]
  rw [size] at budget
  unfold candidateCost
  dsimp only [bs,n]
  omega

end DCH.Unified.Merger.TwoPhaseEngine
