module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PendingMatch
public import DCH.Unified.Merger.DisjointCoreTwoPhase.DropCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

variable {s t : State} {h g : Heap} {w next : Word} {hi cut : BoundRec}
    {j : BandJob} {k : ℕ}

structure Cursor (s : State) (w : Word) (hi : BoundRec) : Prop where
  ptr : saved s (arg 3) = w
  zero : saved s (arg 9) = .nil
  pending : saved s pendingEq = .ptr hi.addr

structure PackedAt (s t : State) (g : Heap) (w head : Word) : Prop where
  heap : t.heap = g
  more : saved t (arg 3) = w
  jobs : saved t (cell 25) = head
  cleared : saved t pendingEq = .nil
  bank : ∀ i, i ≠ arg 3 → i ≠ cell 25 → i ≠ pendingEq → saved t i = saved s i

theorem PackedAt.before {u : State} (out : PackedAt u t g w next)
    (keep : ∀ i, i ≠ arg 3 → i ≠ pendingEq → saved u i = saved s i) :
    PackedAt s t g w next :=
  {out with bank := fun i a b c => (out.bank i a b c).trans (keep i a c)}

theorem end_pending (cur : Cursor s w hi) (body : pendingBody.Runs s t k s.size)
    (cleared : saved t pendingEq = .nil) (zero : saved t (arg 9) = .nil) :
    pendingLoop.Runs s t (k+3) s.size := by
  have ne : s.reg (slot pendingEq) ≠ s.reg (slot (arg 9)) := by
    rw [← reg_saved,← reg_saved,cur.zero,cur.pending];simp
  have done_ : pendingLoop.Runs t t 1 t.size := whileNeq_done (cleared.trans zero.symm)
  exact (whileNeq_step ne body done_).mono le_rfl (by have := body.output_size;omega)

def taggedState (s : State) (a b : Word) := (s.put (port 0) a).put (port 1) b

theorem taggedState_saved (s : State) (a b : Word) :
    saved (taggedState s a b) = saved s := by
  funext i
  simp only [taggedState,reg_saved,Store.put,Function.update_of_ne (apart _ _)]

theorem pending_pair (cur : Cursor s (.ptr j.addr) j.hi)
    (right : j.startR = .ptr j.hi.vertex.addr) (diff : j.addr ≠ j.lo.addr)
    (own : isolated cut .nil) (part : Split s.heap (descriptor cut .nil) g)
    (lk : g.lookup j.addr = some (j.leftHalf cut w))
    (hi : g.lookup j.hi.addr = some (boundRow j.hi)) :
    ∃ t, pendingLoop.Runs s t 102 s.size ∧
      PackedAt s t (g.insert j.addr (j.packed w (saved s (cell 25)))) w (.ptr j.addr) := by
  let v := s.put (port 0) (.ptr j.lo.addr)
  let u := taggedState s (.ptr j.lo.addr) (.ptr j.lo.addr)
  have bank : saved u = saved s := taggedState_saved ..
  have key : saved v = saved s := by funext i;exact Function.update_of_ne (apart _ _) ..
  obtain ⟨t,go,hp,tail,head,nil,save⟩ := finishPair_runs (s:=u) (j:=j)
    (by rw [bank,cur.ptr]) (by rw [bank,cur.zero]) (by rw [bank,cur.pending]) right own part lk hi
  rw [bank] at hp
  have data := (swapSplit part).read lk
  have one := rRead_runs s (slot (arg 3)) 7 (port 0) cur.ptr data
  have two := rRead_runs v (slot (arg 3)) 8 (port 1) ((congrFun key _).trans cur.ptr)
    (show v.heap.lookup j.addr = _ from data)
  have a : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
    rw [← reg_saved,← reg_saved,cur.ptr,cur.zero];simp
  have b : v.reg (port 0) ≠ v.reg (slot (arg 3)) := by
    rw [← reg_saved,key,cur.ptr];simp [v,Store.put,Ne.symm diff]
  have c : v.reg (port 0) ≠ v.reg (slot (arg 9)) := by
    rw [← reg_saved,key,cur.zero];simp [v,Store.put]
  have e : u.reg (port 1) = u.reg (port 0) := by simp +decide [u,taggedState,Store.put]
  have test : inspectEnd.Runs v t 94 s.size := (Routine.seq_runs (port 27) two
    (ifEq_true (Q:=flushEnd) e go)).mono le_rfl (by change max s.size (max s.size s.size) ≤ _;omega)
  have step : pendingBody.Runs s t 99 s.size :=
    (ifEq_false (P:=flushEnd) a (Routine.seq_runs (port 27) one (ifEq_false (P:=discardCuts) b
      (ifEq_false (P:=flushEnd) c test)))).mono le_rfl
      (by change max s.size (max s.size (max s.size (max s.size s.size))) ≤ _;omega)
  rw [bank] at save
  exact ⟨t,end_pending cur step nil ((save _ (by decide) (by decide) (by decide)).trans cur.zero),
    hp,tail,head,nil,save⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
