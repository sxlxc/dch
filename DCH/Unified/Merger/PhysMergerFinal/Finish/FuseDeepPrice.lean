module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePricing
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecComplete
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
namespace Codec
open DisjointCoreCreate DisjointCoreFront SpineFront
open TieBookWrapper (Heap)
variable {I J : Inputs} {K G : Finset Point} {u : Name} {p : Point}
  {x y : Data} {root k₁ k₂ α β cap δ R A : ℕ} {b : Bool} {pkt : List Point}
  {h g f done_ : Heap} {s t : Whole} {a : Anchors} {lo hi : Loc} {vs : List Loc}
  {ll rr : Option Refit} {win : Hull.Window}
  {program : Routine WDeliver 10}

theorem Repaired.energy (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs
    done_ k₁ k₂ ll rr win) :
    Fuse.energy y ≤ Fuse.energy x + pkt.length := by
  have cuts := w.cuts
  obtain ⟨_,survey,_⟩ := w.prior
  obtain ⟨prev,_,_,_,phase,lane,_⟩ := survey.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_⟩ := phase.prior
  obtain ⟨_,ready,_⟩ := link.packet
  have len : vs.length = pkt.length := by simpa [packet] using congrArg List.length ready.points
  obtain ⟨pre,tail,before,after_⟩ := link.model.span
  have other := link.model.other
  let keep := fun v : Loc => v.shortcut.isNone
  have sub : (vs.filter keep).length ≤ pkt.length :=
    (List.length_filter_le _ _).trans_eq len
  have edited : ((prev.lane b).filter keep).length ≤ ((x.lane b).filter keep).length + pkt.length := by
    rw [before,after_]
    simp only [List.filter_append,List.filter_cons,List.filter_nil,List.length_append]
    split_ifs <;> simp only [List.length_cons,List.length_nil] <;> omega
  unfold Fuse.energy Data.all
  rw [cuts,lane,List.filter_append,List.filter_append,List.length_append,List.length_append]
  change ((prev.lane false).filter keep).length + ((prev.lane true).filter keep).length + _ + _ ≤
    ((x.lane false).filter keep).length + ((x.lane true).filter keep).length + _ + _ + _
  cases b <;> simp only [Bool.not_false,Bool.not_true] at other <;> rw [other] <;> omega

theorem prepaid (old : Prepaid (Traversal.indexed α β) cap program) :
    Prepaid (Fuse.indexed α β δ) (cap+δ) program := by
  intro D root I K u k h J G b p pkt g f x a lo hi s regs funds inside split ptr top input
  have init : FundedAt (Traversal.indexed α β) D root I K u
      (invested (Traversal.indexed α β) I K x) h x :=
    ⟨funds.graph,funds.history,funds.extra,rfl⟩
  obtain ⟨t,reg,y,vs,done_,k₁,k₂,ll,rr,win,go,phase,empty,bill⟩ :=
    old (s:=s) regs init inside split ptr top input
  refine ⟨_,_,_,_,_,_,_,_,_,_,go,phase,empty,?_⟩
  intro q u' stream proposal
  refine Fuse.invoice funds.layout.logical.bare (bill proposal) ?_
  change Fuse.energy y ≤ _
  exact phase.energy.trans (Nat.add_le_add_left (by omega) _)

theorem deep_with_energy (width : 1000 ≤ α) :
    EditRuns (Fuse.indexed α β δ) true controller_room
      (price (allotment α β + δ)) (process armed) :=
  controller_priced α β (Fuse.rates α β δ)
    (prepaid (armed_runs activate (debited width estimates) (fun e => e.2.2.1)))

end Codec

end DCH.Unified.Merger.PhysMergerFinal.Finish
