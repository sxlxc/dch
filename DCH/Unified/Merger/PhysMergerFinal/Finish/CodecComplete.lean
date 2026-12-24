module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecFunded
import Mathlib.Tactic

/-! The deep branch of the merger has a single bounded program. It suffices to provide the superficial branch. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open TieBookWrapper (delivered volume)
open DisjointCoreBack
variable {α β cap R A : ℕ} {program : Routine WDeliver 10}

theorem controller_priced (α β : ℕ) (rates : Pricing)
    (charge : Prepaid { Traversal.indexed α β with pricing := rates } cap program) :
    EditRuns { Traversal.indexed α β with pricing := rates } true controller_room (price cap) (process program) := by
  intro D root I K u k h J G b p pkt flip f g x m funds _ ends packed deep edit split ptr top dir input
  obtain ⟨a,lo,hi,inside⟩ := inside_at funds ends packed (deep.mp rfl) edit
  obtain rfl := inside.no_flip
  let s := m.base (R:=WWhole) (K:=32)
  let extra := m.extra (R:=WWhole) (K:=32)
  obtain ⟨t,reg,y,vs,done_,k₁,k₂,ll,rr,win,go,phase,empty,bill⟩ :=
    charge (s:=s) extra funds inside split ptr top input
  rw [show s.extend extra = m from Store.extend_base _] at go
  obtain ⟨q,u',stream,proposal,rows⟩ := phase.canonical D
  have old : FundedAt (Traversal.indexed α β) D root I K u
      (invested (Traversal.indexed α β) I K x) h x :=
    ⟨funds.graph,funds.history,funds.extra,rfl⟩
  have orig := phase.funded proposal old dir input empty rows
  let z := Codec.candidate x y ll rr stream
  have next : FundedAt { Traversal.indexed α β with pricing := rates } D root J G u'
      (rates.balance J G z) (finalHeap win D I J G u' p q) z :=
    ⟨orig.graph,orig.history,orig.extra,rfl⟩
  obtain ⟨_,_,_,live,logic,bases,_,ov,_⟩ := next.graph
  obtain ⟨v,core,run,root',out,mask⟩ := phase.candidate_runs proposal live logic bases ov reg
  have bound : (delivered I J p).length ≤ volume I + pkt.length := by
    obtain ⟨_,eq⟩ := ordinaryEdit edit
    rw [←eq,delivered,ite_eq_right (by rw [eq];exact inside.gone)]
    exact (MergerCharges.report_space (side:=b) (p:=p)).trans (by unfold volume;omega)
  have budget := bill proposal
  have time := Nat.mul_le_mul_right (1+pkt.length+(I.report J).length)
    (show cap+3800 ≤ price cap from le_max_left ..)
  have gone : delivered I J p = I.report J := ite_eq_right inside.gone
  have space := Nat.mul_le_mul_right (volume I+pkt.length)
    (show C_spine+6 ≤ price cap from le_max_right ..)
  have full := Routine.seq_runs (initial 19) go run
  refine ⟨v,u',_,core,_,full.mono le_rfl ?_,root',⟨_,_,next,next.layout,proposal.tags,mask⟩,
    out,proposal.keep,?_⟩
  · have old : s.size = h.keys.card + f.keys.card := by
      change m.heap.keys.card = _
      rw [split.size,packed.keys]
    have first := funds.rep.live_space
    have sz := phase.size
    have min : 1 ≤ volume I := by unfold volume;omega
    rw [Nat.add_mul,Nat.mul_add C_spine] at space
    omega
  rw [show k = rates.balance I K x from funds.amount,gone]
  rw [Nat.add_mul] at time
  change k₁ + k₂ + rates.balance J G z ≤ rates.balance I K x + _ at budget
  omega


theorem controller_indexed (charge : Prepaid (Traversal.indexed α β) cap program) :
    EditRuns (Traversal.indexed α β) true controller_room (price cap) (process program) :=
  controller_priced α β _ charge

theorem indexed_deep (width : 1000 ≤ α) :
    EditRuns (Traversal.indexed α β) true controller_room (price (allotment α β)) (process armed) :=
  controller_indexed (armed_runs activate (debited width estimates) (fun e => e.2.2.1))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
