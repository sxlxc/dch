module

public import DCH.Unified.Bootstrap.Functor.EraseBank
public import DCH.Unified.Bootstrap.Functor.Scratch
import Mathlib.Tactic

/-! Separate a rank into descriptor cells, old chunk trees and block
heaps. Neither the incoming descriptor nor its placement is known yet. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

def historySet (vs : List (Slot j)) := vs.toFinset.biUnion Slot.hist

structure Peers (J : PhysJoinDelete M) (b : TicketBook) (tk : ℕ → ℕ) (keys : Finset ℕ)
    (vs : List (Slot j)) (blocks chunks cells : Rows 12) : Prop where
  owned : Blocks12 J (ticketDir b tk) (historySet vs) (vs.map Slot.operand) blocks
  apart : (vs.map Slot.operand).Pairwise (fun a b => Disjoint a.live b.live)
  links : queueCells cells (vs.map Slot.operand)
  retire : RetireQueue J b tk keys cells vs chunks
  keysEq : cells.keys = (queueIds (vs.map Slot.operand)).toFinset
  unique : (queueIds (vs.map Slot.operand)).Nodup
  dom : ∀ p ∈ historySet vs, p ∈ b.domain

theorem blocks_grow {U W : Finset Point} {xs a}
    (ok : Blocks12 J (ticketDir b tk) U xs a) (sub : U ⊆ W) :
    Blocks12 J (ticketDir b tk) W xs a := by
  induction ok with
  | nil => exact .nil
  | cons bk domain pos sep _ ih => exact .cons bk (domain.trans sub) pos sep ih

theorem retire_move {m n a : Rows 12} {keys} {vs : List (Slot j)}
    (ok : RetireQueue J b tk keys m vs a)
    (sub : ∀ i ∈ queueIds (vs.map Slot.operand), n.lookup i = m.lookup i) :
    RetireQueue J b tk keys n vs a := by
  induction ok with
  | nil => exact .nil
  | @cons v vs _ _ st rd rb head tail next sep _ ih =>
    exact .cons st ((sub v.addr List.mem_cons_self).trans rd) rb head tail next sep
      (ih (fun i h => sub i (.tail _ h)))

theorem stored_dir (book : TicketRep12 ts b rt cnt pow hd dir) (other : Rows 12)
    {U : Finset Point} (dom : ∀ p ∈ U, p ∈ b.domain) :
    DirStored10 (ticketDir b dir.tkAddr) (Barrier.projectN 2 (ts ∪ other)) U := by
  obtain ⟨names, inj⟩ := book.dirStored10 (S := U) (fun _ h => dom _ h)
  rw [Barrier.projectN_union]
  refine ⟨?_, inj⟩
  intro p hp
  obtain ⟨w, rd, fields⟩ := names _ hp
  exact ⟨w, (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd, fields⟩

def incomingSlot (J : PhysJoinDelete M) (q : Payload j) (l : Tier j) (s : AddStore J)
    (z : Operand) (o : Rows 12) : Slot j :=
  ⟨scratchAddr J s, l.route, z.root, z.handle, z.hist, z.live, q.weight, z.phi,
    s.reg (edit J 0), s.reg (edit J 1), s.reg (edit J 2), q.chunks, z.rows, o⟩

theorem incoming_stored (hold : Holding J b dir.tkAddr ts d q s z o c cs)
    (book : TicketRep12 ts b rt cnt pow hd dir)
    (pos : 0 < q.weight) (content : q.chunks.flatten = UpperChain q.live) :
    Slot.Stored J b dir.tkAddr ts.keys (incomingSlot J q l s z o) := by
  refine ⟨?_, hold.tree, content.trans (congrArg UpperChain hold.live.symm), pos, ?_⟩
  · change Block12 J _ z.root z.handle z.hist z.live q.weight z.phi z.rows
    rw [← hold.weight]; exact hold.block
  · intro p hp
    have mem := hold.dom p hp
    obtain ⟨_, rd, _⟩ := book.pointAt12 mem
    exact ⟨mem, Finmap.mem_of_lookup_eq_some rd⟩

theorem slot_head_eq (vs : List (Slot j)) : firstSlot vs = slotHead vs := by
  cases vs <;> rfl

end DCH.Unified.Bootstrap.Functor
