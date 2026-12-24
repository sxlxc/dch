module

public import DCH.Merger.Machine.ReplaceSymbolicRouted
import Mathlib.Tactic

/-! Compute each native skip/search decision using the same cursor that provides the search arguments. The ray guard reads the opposite tip directly and leaves the finger probe to an accepted request. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}

namespace Native

def rayGate (i : Ray) : Code := .seq (rayRequest i) <|
  .branch (.equal 18 5) .skip <|
    .seq (BridgeCode.load (header (!i.1)) (endField i.2) 36) (RayScan.rayGuards i.2)

def gapGate : Code := .seq orderSources <| .seq GapBinding.detect <|
  .branch (.equal 18 5) .skip gapProbe

def gate : Cursor → Code
  | ⟨.ptr _,_,_⟩ => CrossingRoute.gate
  | ⟨.nil,i::_,_⟩ => rayGate i
  | ⟨.nil,[],_⟩ => gapGate
  | _ => .skip

def Tested (input : Mem) (code : Code) (b : Bool) : Prop :=
  ∃u,code.exec input=some u ∧ (u.reg 18≠.nil ↔ b=true)

def charge (c : Cursor) (code : Code) (b : Bool) (i : ℕ) :=
  (gate c).cost+1+i+(if b then code.cost else 0)

/-- A field-four update shares a single cursor between the test and the search. -/
inductive Decisions (v : Mem) : Cursor → List Bool → ℕ → Prop where
  | done : Decisions v stop [] 0
  | step {c c' : Cursor} {input : Mem} {code : Code} {b : Bool} {jobs : List Bool} {i n : ℕ}
      (next : Next v c input code c' i)
      (test : Tested input (gate c) b)
      (tail : Decisions v c' jobs n) :
      Decisions v c (b::jobs) (charge c code b i+n)

theorem Decisions.append_finite {qs : List Ticket} {fs : List (Option ExecutedSearch)}
    (ready_ : C.toWorld.Ready v) (valid : ∀q∈qs,TicketAt C Y q v.heap)
    (links : Links v.heap 4 (FiniteQueue.ids qs) .nil) (history : History C Y h k qs fs)
    {bs : List Bool} {n : ℕ} (last : Decisions v ⟨.nil,allRays,true⟩ bs n) :
    ∃j,Decisions v ⟨nextAt (FiniteQueue.ids qs) .nil,allRays,true⟩ (fs.map Option.isSome++bs) j ∧
      j≤(fs.map (RepairBatch.tick C.link)).sum+n := by
  induction history with
  | nil => exact ⟨_,last,by simp⟩
  | @cons h k t q job qs fs active update init _ ih =>
    obtain ⟨l,tail,price⟩ := ih (fun _ m => valid _ (List.mem_cons_of_mem _ m)) links.2
    let cur : Cursor := ⟨.ptr q.id,allRays,true⟩
    let u := v.put 36 (.ptr q.id)
    obtain ⟨z,call,_,flag,_⟩ := CrossingRoute.gate_exec u q.proposal q.x C.lo C.hi
      (valid _ List.mem_cons_self).column rfl ready_.gl ready_.gh ready_.nul ready_.lv ready_.hv
    have seen : Tested u (gate cur) job.isSome := by
      refine ⟨z,call,?_⟩
      rw [flag,active]
      unfold FiniteQueue.Ticket.tagged
      split <;> simp_all only [ne_eq,not_false_eq_true,not_true_eq_false,reduceCtorEq]
    have cost : charge cur CrossingRoute.prepare job.isSome 1≤RepairBatch.tick C.link job := by
      change CrossingRoute.gate.cost+1+1+(if job.isSome then CrossingRoute.prepare.cost else 0)≤_
      cases job <;> simp only [RepairBatch.tick,CrossingRoute.bindingTime,CrossingRoute.searchOverhead,
        Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,Option.isSome_some,
        Option.isSome_none,Bool.false_eq_true,ite_false,ite_true] <;> omega
    refine ⟨_,.step (.finite links.1) seen tail,?_⟩
    rw [List.map_cons,List.sum_cons,Nat.add_assoc]
    exact Nat.add_le_add cost price

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
