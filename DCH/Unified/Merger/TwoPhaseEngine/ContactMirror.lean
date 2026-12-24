module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanAfter
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open GuardWindowBridge Schedule CertRefine Fusion
variable {a b : Event} {h g : Heap} {r : Exact.Query} {events : List Event}


def far (east : Bool) (q : Exact.Query) := if east then q.c else q.d

def reflected (q : Exact.Query) (i : ℕ) : Line :=
  ⟨i,q.a,q.b,none,none,none⟩

def descriptor (east : Bool) (q : Exact.Query) (i j : ℕ) : BoundRec :=
  ⟨j,.equality,far east q,some (reflected q i)⟩

structure Ticket (h : Heap) (a : Event) (east : Bool) (q : Exact.Query) : Prop where
  event : h.lookup a.slot = some a.row
  sep : a.row 2 = .ptr a.query.sep
  data : h.lookup a.query.sep = some (divider q)
  cache : Wing.Backlink h (far east q)

theorem Ticket.mono (ticket : Ticket f a east q) (inc : Seed.Contains f h) :
    Ticket h a east q := by
  obtain ⟨_,lk,ptr⟩ := ticket.cache
  exact ⟨inc _ _ ticket.event,ticket.sep,inc _ _ ticket.data,_,inc _ _ lk,ptr⟩

def mirrorEnd (east : Bool) : Step R_tp 10 := .seqList [
  .read (port 11) 2 (port 1),.read (port 1) 1 (port 2),.read (port 1) 2 (port 3),
  .read (port 1) (if east then 3 else 4) (port 4),.read (port 4) 6 (port 5),
  .alloc (port 6),.write (port 6) 0 (port 2),.write (port 6) 1 (port 3),
  .const 0 (port 7),.alloc (port 8),.write (port 8) 0 (port 7),
  .write (port 8) 1 (port 4),.write (port 8) 2 (port 6),.write (port 8) 4 (port 5)]

structure Copied (s t : State) (east : Bool) (q : Exact.Query) (i j : ℕ) : Prop where
  heap : t.heap = (s.heap.insert i (lineRow (reflected q i))).insert j (boundRow (descriptor east q i j))
  line : i ∉ s.heap
  bound : j ∉ s.heap.insert i (lineRow (reflected q i))
  ptr : t.reg (port 8) = .ptr j
  addr : t.reg (port 5) = .ptr (far east q).addr
  bank : saved t = saved s
  high : ∀ k : Fin 32, 9 ≤ k.val → t.reg (port k) = s.reg (port k)

theorem mirrorEnd_runs (ticket : Ticket s.heap a east q) (head : s.reg (port 11) = .ptr a.slot) :
    ∃ t i j, ((mirrorEnd east).toRoutine (port 27)).Runs s t 27 (s.size+2) ∧
      Copied s t east q i j := by
  obtain ⟨ev,sep,rd,⟨_,cache,addr⟩⟩ := ticket
  let i := s.heap.keys.sup Nat.succ
  let j := (s.heap.insert i (lineRow (reflected q i))).keys.sup Nat.succ
  let d := descriptor east q i j
  let u := (((s.put (port 1) (.ptr a.query.sep)).put (port 2) (.ptr q.a.cache)).put
    (port 3) (.ptr q.b.cache)).put (port 4) (.ptr d.vertex.cache)
  let t : State := ⟨((((u.put (port 5) (.ptr d.vertex.addr)).put (port 6) (.ptr i)).put
    (port 7) (.scalar 0)).put (port 8) (.ptr j)).reg,
    (s.heap.insert i (lineRow (reflected q i))).insert j (boundRow d)⟩
  have z : divider q (if east then 3 else 4) = .ptr d.vertex.cache := by cases east <;> rfl
  have ln : Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0
      (.ptr q.a.cache)) 1 (.ptr q.b.cache) = lineRow (reflected q i) := by funext k;fin_cases k <;> rfl
  change s.heap.lookup d.vertex.cache = _ at cache
  change _ = Word.ptr d.vertex.addr at addr
  have ex : (mirrorEnd east).exec s = some t := by
    simp +decide [mirrorEnd,Step.seqList,Step.exec,Store.put,head,ev,sep,rd,z,
      show divider q 1 = .ptr q.a.cache from rfl,show divider q 2 = .ptr q.b.cache from rfl,
      cache,addr,ln,t,u,i,j]
    congr 1;funext k;fin_cases k <;> rfl
  refine ⟨t,i,j,(Step.sound _ _ ex).1,rfl,FingerTree24Mut.fresh_notMem_heap _,FingerTree24Mut.fresh_notMem_heap _,?_,?_,?_,?_⟩
  · simp [t,Store.put]
  · simp +decide [t,Store.put,d,descriptor]
  · funext k;simp only [reg_saved,t,u,Store.put,Function.update_of_ne (apart _ _)]
  intro k hk
  simp (disch := apply Fusion.ports;omega) only [t,u,Store.put,Function.update_of_ne]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
