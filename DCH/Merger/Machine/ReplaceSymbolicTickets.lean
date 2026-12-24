module

public import DCH.Merger.Machine.ReplaceSymbolicSnapshot
import Mathlib.Tactic

/-! For a finite crossing, use the cursor in register 36, the stored support pairs and exactly one field-four read to advance. The work is part of the native ticket charge. -/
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
open CrossingRoute (order prepare first last)

inductive Tickets (v : Mem) : Word → List (Option Args) → ℕ → Prop where
  | done : Tickets v .nil [] 0
  | cons {i : ℕ} {next : Word} {a : Option Args} {ps : List (Option Args)} {j k : ℕ}
      (take : Load v (v.put 36 (.ptr i)) prepare a j)
      (advance : FingerTree.Code.read v.heap i 4=some next)
      (tail : Tickets v next ps k) :
      Tickets v (.ptr i) (a::ps) (j+1+k)

private theorem crossing {q : Ticket} (all_ : Complete Y C.toWorld) (dis : exclusive Y)
    (zero : v.reg 19=.scalar 0) (ticket : TicketAt C Y q v.heap)
    (update : CrossingRoute.Updated Y h k C.loc C.room q.id q.tagged e.finish (order q.proposal)
      (first q.proposal (order q.proposal)) (last q.proposal (order q.proposal)) true false C.xs)
    (init : Launched Y C.bank e) (fits : Supplied Y C.toWorld e a) :
    Load v (v.put 36 (.ptr q.id)) prepare (some a) prepare.cost := by
  let rev := order q.proposal
  have mx : first q.proposal rev∈C.xs rev := by
    cases rev;exact ticket.source.left.members.1;exact ticket.source.right.members.1
  have my : last q.proposal rev∈C.xs (!rev) := by
    cases rev;exact ticket.source.right.members.2;exact ticket.source.left.members.2
  obtain ⟨l,r,left,right,out,inc,_⟩ := update.slots
  rw [same all_ dis fits init mx my left right out inc]
  let u := v.put 36 (.ptr q.id)
  have z : u.reg 19=.scalar 0 := (show u.reg 19=v.reg 19 from rfl).trans zero
  obtain ⟨s,run,port⟩ := CrossingRoute.prepare_exec u q.proposal ticket.stored rfl z
  refine .run run ⟨port.heap,port.left,port.right,?_,?_⟩
  · intro g
    exact (port.headers g).trans (Function.update_of_ne (by cases routed rev g <;> decide) ..)
  · intro g f
    exact (port.heads g f).trans (Function.update_of_ne (by cases routed rev g <;> cases f <;> decide) ..)

private theorem crossing_bound (f : Fin 9) (e : ExecutedSearch) :
    prepare.cost+1≤tick f (some e) := by
  simp only [RepairBatch.tick,CrossingRoute.bindingTime,CrossingRoute.searchOverhead,Option.map_some,Option.getD_some]
  omega

theorem tickets {qs : List Ticket} {fs : List (Option ExecutedSearch)} {ps : List (Option Args)}
    (all_ : Complete Y C.toWorld) (dis : exclusive Y) (zero : v.reg 19=.scalar 0)
    (valid : ∀q∈qs,TicketAt C Y q v.heap) (links : Links v.heap 4 (FiniteQueue.ids qs) .nil)
    (history : History C Y h k qs fs) (ports : List.Forall₂ (Fits Y C.toWorld) fs ps) :
    ∃n,Tickets v (nextAt (FiniteQueue.ids qs) .nil) ps n ∧ n≤(fs.map (tick C.link)).sum := by
  induction history generalizing ps with
  | nil =>
    cases ports
    exact ⟨0,.done,le_rfl⟩
  | @cons h k t q job qs fs active update init _ ih =>
    cases ports with
    | @cons _ arg _ ps fit rest =>
      obtain ⟨n,tail,price⟩ := ih (fun _ m => valid _ (List.mem_cons_of_mem _ m)) links.2 rest
      rw [List.map_cons,List.sum_cons]
      cases job with
      | none =>
        cases arg with
        | none =>
          refine ⟨_,.cons .skip links.1 tail,Nat.add_le_add ?_ price⟩
          unfold RepairBatch.tick
          omega
        | some => contradiction
      | some e =>
        cases arg with
        | none => contradiction
        | some a =>
          obtain ⟨_,ran,eq⟩ := init e rfl
          rw [←eq] at update
          have start := crossing all_ dis zero (valid _ List.mem_cons_self) update ran fit
          exact ⟨_,.cons start links.1 tail,Nat.add_le_add (crossing_bound _ _) price⟩

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
