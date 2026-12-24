module

public import DCH.Merger.Machine.PhysicalChain
import Mathlib.Tactic

/-! Merge the two caller-supplied ascending lists into a descending
thread in their own cells. The base pointers and both original source
lists are preserved. The stack scan then reads this thread directly. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.MergeMachine
open PointerMachine FingerTree.Code FingerTree.Code.Flow

def blocks (b : Fin 8) : Block (Fin 8) :=
  match b.val with
  | 0 => ⟨[],.equal 0 3 1 2⟩
  | 1 => ⟨[],.equal 1 3 6 5⟩
  | 2 => ⟨[],.equal 1 3 4 3⟩
  | 3 => ⟨[.read 0 0 4,.read 1 0 5,.read 4 0 4,.read 5 0 5],.less 5 4 5 4⟩
  | 4 => ⟨[.put ⟨0,6,2⟩,.copy 0 2,.read 0 1 0],.go 0⟩
  | 5 => ⟨[.put ⟨1,6,2⟩,.copy 1 2,.read 1 1 1],.go 0⟩
  | 6 => ⟨[.copy 2 0,.clear 2],.go 7⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 8) (m : Memory) := state blocks (entry blocks b) m
abbrev Run (b c : Fin 8) (m n : Memory) (k : ℕ) := Trace (machine blocks) (At b m) (At c n) k m.heap.keys.card

private theorem compose {b c d : Fin 8} {m n z : Memory} {i j : ℕ}
    (first : Run b c m n i) (tail : Run c d n z j) (same : n.heap.keys = m.heap.keys) :
    Run b d m z (i+j) := by simpa [same] using first.then_ tail

def decision : List Cell → List Cell → Fin 8
  | [], [] => 6
  | [], _::_ => 5
  | _::_, [] => 4
  | p::_,q::_ => if q.point.1 < p.point.1 then 5 else 4

def merge (A B : List Cell) := List.merge A B (fun p q => decide (p.point.1 ≤ q.point.1))

structure Fixed (m n : Memory) : Prop where
  heap : n.heap=m.heap
  regs : ∀ i, i.val < 4 → n.regs i=m.regs i

theorem dispatch (xs ys : List Cell) (m : Memory) (sx : Chain m.heap 1 xs) (sy : Chain m.heap 1 ys)
    (px : m.regs 0=head xs) (py : m.regs 1=head ys) (zero : m.regs 3=.nil) :
    ∃ n, Run 0 (decision xs ys) m n 7 ∧ Fixed m n := by
  have go := block blocks (b:=0) (dst:=if head xs=.nil then 1 else 2) (m:=m) (n:=m) rfl
    (by simp [blocks,Jump.target,px,zero])
  have go' : Run 0 (if head xs=.nil then 1 else 2) m m 1 := by simpa [blocks] using go
  cases xs with
  | nil =>
    simp only [head,ite_true] at go'
    have test := block blocks (b:=1) (dst:=if head ys=.nil then 6 else 5) (m:=m) (n:=m) rfl
      (by simp [blocks,Jump.target,py,zero])
    have run := compose go' (show Run 1 _ m m 1 by simpa [blocks] using test) rfl
    refine ⟨m,?_,rfl,fun _ _ => rfl⟩
    cases ys <;> simpa [decision,head] using run.weaken (show 1+1≤7 by decide) le_rfl
  | cons p ps =>
    simp only [head,reduceCtorEq,ite_false] at go'
    have test := block blocks (b:=2) (dst:=if head ys=.nil then 4 else 3) (m:=m) (n:=m) rfl
      (by simp [blocks,Jump.target,py,zero])
    have run := compose go' (show Run 2 _ m m 1 by simpa [blocks] using test) rfl
    cases ys with
    | nil => exact ⟨m,by simpa [decision,head] using run.weaken (show 1+1≤7 by decide) le_rfl,rfl,fun _ _ => rfl⟩
    | cons q qs =>
      obtain ⟨prow,pl,pbase,_,⟨pr,prl,px',_⟩,_⟩ := sx
      obtain ⟨qrow,ql,qbase,_,⟨qr,qrl,qx',_⟩,_⟩ := sy
      let reg := Function.update (Function.update (Function.update (Function.update m.regs 4 (.ptr p.base))
        5 (.ptr q.base)) 4 (.scalar p.point.1)) 5 (.scalar q.point.1)
      let n : Memory := ⟨reg,m.heap⟩
      have rd := block blocks (b:=3) (dst:=decision (p::ps) (q::qs)) (m:=m) (n:=n)
        (by simp [blocks,runOps,Op.apply,px,py,head,pl,ql,pbase,qbase,prl,qrl,px',qx',n,reg,Function.update])
        (by simp [blocks,Jump.target,n,reg,Function.update,decision])
      have st := compose (show Run 0 3 m m 2 by simpa [head] using run) (show Run 3 _ m n 5 by simpa [blocks,Op.allocations] using rd) rfl
      exact ⟨n,st,rfl,fun i hi => by simp [n,reg,Function.update,show i≠4 by omega,show i≠5 by omega]⟩

def cursor (right : Bool) : Fin 10 := if right then 1 else 0

theorem take_head_framed (right : Bool) (p : Cell) (ps acc : List Cell) (m : Memory)
    (src : Chain m.heap 1 (p::ps)) (out : Chain m.heap 6 acc)
    (pc : m.regs (cursor right)=.ptr p.addr) (ac : m.regs 2=head acc) (fresh : p.addr ∉ acc.map Cell.addr) :
    ∃ n, Run (if right then 5 else 4) 0 m n 4 ∧ (∀ i,i≠p.addr → n.heap.lookup i=m.heap.lookup i) ∧ Preserves m.heap n.heap 6 ∧
      n.regs (cursor right)=head ps ∧ n.regs (cursor (!right))=m.regs (cursor (!right)) ∧
      n.regs 2=head (p::acc) ∧ n.regs 3=m.regs 3 ∧ Chain n.heap 6 (p::acc) := by
  obtain ⟨r,lk,base,next,point,_⟩ := src
  let row := Function.update r 6 (head acc)
  let heap := m.heap.insert p.addr row
  let n : Memory := ⟨Function.update (Function.update m.regs 2 (.ptr p.addr)) (cursor right) (head ps),heap⟩
  have seg := block blocks (b:=if right then 5 else 4) (dst:=0) (m:=m) (n:=n)
    (by cases right <;> simp_all [cursor,blocks,runOps,Op.apply,change,row,heap,n,Function.update])
    (by cases right <;> rfl)
  refine ⟨n,?_,fun _ hi => Finmap.lookup_insert_of_ne _ hi,Preserves.edit lk 6 _,by simp [n],?_,?_,?_,row,by simp [n,heap],by simpa [row,Function.update] using base,
    by simp [row],point.edit lk (f:=6) (by decide) (by decide) _,out.edit lk (j:=6) (by decide) (by decide) (.inr fresh) _⟩
  · cases right <;> simpa [blocks,Op.allocations] using seg
  all_goals cases right <;> simp [n,cursor,head,Function.update]

theorem take_head (right : Bool) (p : Cell) (ps acc : List Cell) (m : Memory)
    (src : Chain m.heap 1 (p::ps)) (out : Chain m.heap 6 acc)
    (pc : m.regs (cursor right)=.ptr p.addr) (ac : m.regs 2=head acc) (fresh : p.addr ∉ acc.map Cell.addr) :
    ∃ n, Run (if right then 5 else 4) 0 m n 4 ∧ Preserves m.heap n.heap 6 ∧
      n.regs (cursor right)=head ps ∧ n.regs (cursor (!right))=m.regs (cursor (!right)) ∧
      n.regs 2=head (p::acc) ∧ n.regs 3=m.regs 3 ∧ Chain n.heap 6 (p::acc) := by
  obtain ⟨n,run,_,others⟩ := take_head_framed right p ps acc m src out pc ac fresh
  exact ⟨n,run,others⟩

structure Outcome (xs ys acc : List Cell) (m n : Memory) : Prop where
  run : Run 0 7 m n (11*(xs.length+ys.length)+10)
  frame : Preserves m.heap n.heap 6
  source : Chain n.heap 6 ((merge xs ys).reverse++acc)
  start : n.regs 0=head ((merge xs ys).reverse++acc)
  empty : n.regs 1=.nil
  null : n.regs 2=.nil
  outside : ∀ i,i∉(xs++ys).map Cell.addr → n.heap.lookup i=m.heap.lookup i

end DCH.Merger.Physical.MergeMachine
