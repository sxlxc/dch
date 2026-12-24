module

public import DCH.Hull.ChartSlotReserveStack
import Mathlib.Tactic

/-! Clear and reissue all nine payload fields, with a link in each direction while the call runs. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

def reuse (r : Fin R) : Steps R :=
  ops [.assignment (.copy (prev R) (port r)),.read (prev R) 9 (prev R)]

def acquire (r : Fin R) : Op R :=
  .branch (.equal (prev R) (null R)) (blankPtr (R:=R) (F:=9) (port r))
    ((reuse r).code (head R))

def fill (r : Fin R) : Steps R :=
  ops [.write (port r) 0 (null R),.write (port r) 1 (null R),
    .write (port r) 2 (null R),.write (port r) 3 (null R),
    .write (port r) 4 (null R),.write (port r) 5 (null R),
    .write (port r) 6 (null R),.write (port r) 7 (null R),.write (port r) 8 (null R),
    .write (port r) 9 (head R),.write (port r) 10 (port r),
    .assignment (.copy (port r) (head R))]

def issue (r : Fin R) : Op R :=
  .seq (head R) (acquire r) ((fill r).code (head R))

def extend (s : State R) (a : ℕ) (r : Fin R) : State R :=
  ⟨Function.update s.reg r (.ptr a),s.heap.insert a (fun _ => .nil)⟩

structure Acquired (s : State R) (k : Rows 11) (u : Host R) (a b : ℕ) (r : Fin R) : Prop where
  slot : ∃v,u.heap=k.insert a v
  ports : ∀j,u.reg (port j)=(extend s a r).reg j
  hi : u.reg (head R)=.ptr (a-1)
  free : u.reg (prev R)=nextFree (a+1) (max (a+1) b)
  nil_ : u.reg (null R)=.nil

theorem pushed (old : View z a b s t) (r j : Fin R) :
    Function.update t.reg (port r) (Word.ptr a) (port j)=(extend s a r).reg j := by
  by_cases eq : j=r
  · subst j;simp [extend]
  rw [Function.update_of_ne (by simp [port,eq] : port j≠port r),old.ports]
  exact (Function.update_of_ne eq ..).symm

theorem acquire_runs (old : View z a b s t) (r : Fin R) :
    ∃u,(acquire r).Runs t u 5 (t.size+1) ∧ Acquired s t.heap u a b r := by
  by_cases room : a<b
  · obtain ⟨v,rd,link⟩ := old.shape.free room
    have hd : t.reg (prev R)=.ptr a := by rw [old.free,nextFree,ite_eq_left room]
    have no : (Comparison.equal (prev R) (null R)).target t=some false := by
      simp [Comparison.target,hd,old.nil_]
    let u := (t.put (port r) (.ptr a)).put (prev R) (nextFree (a+1) b)
    have exec : (reuse r).exec t=some u := by
      have ne : prev R≠port r := (port_ne r 1).symm
      simp [reuse,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u,hd,ne,rd,link]
    have go := Routine.branch_runs (P:=blankPtr (R:=R) (F:=9) (port r)) no
      ((reuse r).sound (head R) exec).1
    refine ⟨u,go.mono le_rfl (by simp),⟨v,?_⟩,
      fun j => (Function.update_of_ne (port_ne j 1) ..).trans (pushed old r j),?_,?_,?_⟩
    · change t.heap=_
      apply Finmap.ext_lookup
      intro j
      by_cases eq : j=a
      · subst j;simp [rd]
      exact (Finmap.lookup_insert_of_ne _ eq).symm
    · exact (Function.update_of_ne (extra_ne (by decide : (0 : Fin 4)≠1)) ..).trans
        ((Function.update_of_ne (port_ne r 0).symm ..).trans old.hi)
    · rw [max_eq_right room]
      exact Function.update_self ..
    exact (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠1)) ..).trans
      ((Function.update_of_ne (port_ne r 3).symm ..).trans old.nil_)
  have e : a=b := le_antisymm old.shape.bound (Nat.le_of_not_gt room)
  subst b
  have hd : t.reg (prev R)=.nil := by simp [old.free,nextFree]
  have yes : (Comparison.equal (prev R) (null R)).target t=some true := by
    simp [Comparison.target,hd,old.nil_]
  let u : Host R := ⟨Function.update t.reg (port r) (.ptr a),t.heap.insert a (fun _ => .nil)⟩
  have alloc : (blankPtr (R:=R) (F:=9) (port r)).Runs t u 1 (t.size+1) := by
    have run := blankPtr_runs (R:=R) (F:=9) t (port r)
    dsimp only at run
    rw [show t.heap.keys.sup Nat.succ=a from old.shape.limit] at run
    exact run
  have go := Routine.branch_runs (Q:=(reuse r).code (head R)) yes alloc
  refine ⟨u,go.mono (by decide) (by simp),⟨_,rfl⟩,pushed old r,
    (Function.update_of_ne (port_ne r 0).symm ..).trans old.hi,?_,
    (Function.update_of_ne (port_ne r 3).symm ..).trans old.nil_⟩
  rw [show nextFree (a+1) (max (a+1) a)=.nil by simp [nextFree]]
  exact (Function.update_of_ne (port_ne r 1).symm ..).trans hd

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

theorem filled (v : Row) (a : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update v 0 .nil) 1 .nil) 2 .nil) 3 .nil)
      4 .nil) 5 .nil) 6 .nil) 7 .nil) 8 .nil) 9 (.ptr (a-1))) 10 (.ptr a)=made a := by
  funext j;fin_cases j <;> rfl

theorem issue_runs (old : View z a b s t) (r : Fin R) :
    ∃u,(issue r).Runs t u 30 (t.size+1) ∧
      View z (a+1) (max (a+1) b) (extend s a r) u := by
  obtain ⟨v,go,act⟩ := acquire_runs old r
  obtain ⟨row,slot⟩ := act.slot
  have ptr : v.reg (port r)=.ptr a := (act.ports r).trans (Function.update_self ..)
  let u : Host R := ⟨Function.update v.reg (head R) (.ptr a),t.heap.insert a (made a)⟩
  have exec : (fill r).exec v=some u := by
    simp [fill,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,slot,ptr,act.nil_,act.hi,u,filled]
  have run := Routine.seq_runs (head R) go ((fill r).sound (head R) exec).1
  refine ⟨u,run.mono le_rfl (max_le le_rfl go.output_size),old.shape.issue,?_,?_,?_,?_⟩
  · exact fun j => (Function.update_of_ne (port_ne j 0) ..).trans (act.ports j)
  · exact Function.update_self ..
  · exact (Function.update_of_ne (extra_ne (by decide : (1 : Fin 4)≠0)) ..).trans act.free
  exact (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠0)) ..).trans act.nil_

end DCH.PointerMachine.Reserve9
