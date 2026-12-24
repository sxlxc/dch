module

public import DCH.Hull.ChartGrowthStore
import Mathlib.Tactic

/-! Read a survivor while protecting the old allocation chain. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

def read : Script ((9+K)+4) 6 := ops
  [.read (aux 1) 0 (io 1),.read (aux 1) 1 (io 2),.read (aux 1) 2 (aux 1),
    .assignment (.constant 1 (io 0)),.assignment (.arithmetic .sub (aux 2) (io 0) (aux 2))]

def more : Comparison ((9+K)+4) := .less (aux 3) (aux 2)

structure Cursor (old : Rows 6) (s : Buffer K) (ps : List Point) (head : Word) : Prop where
  unread : Entries old (s.reg (aux 1)) ps
  left : s.reg (aux 2)=.scalar ps.length
  zero : s.reg (aux 3)=.scalar 0
  first : s.reg (aux 0)=head

theorem Cursor.go {old s p ps head} (in_ : Cursor (K:=K) old s (p::ps) head) :
    more.target s=some true := by
  simp [more,Comparison.target,in_.left,in_.zero];positivity

theorem Cursor.done_ {old s head} (in_ : Cursor (K:=K) old s [] head) :
    more.target s=some false := by
  simp [more,Comparison.target,in_.left,in_.zero]

theorem Cursor.bank {old s ps head} (cr : Cursor (K:=K) old s ps head)
    (t : Memory K 6) : Cursor old (t.extend s.extra) ps head := by
  obtain ⟨a,b,c,d⟩ := cr
  constructor <;> simp only [aux,Store.extend,Fin.addCases_right,Store.extra] <;> assumption

@[simp] theorem io_ne {i j : Fin 9} (ne : i≠j) : io (K:=K) i ≠ io j := by simp [io,Arena.port,port,ne]
@[simp] theorem aux_ne {i j : Fin 4} (ne : i≠j) : aux (K:=K) i ≠ aux j := by simp [aux,ne]

theorem read_runs {old p ps head} (s : Buffer K) (cr : Cursor old s (p::ps) head)
    (keep : ∀ i row, old.lookup i=some row → s.heap.lookup i=some row) :
    ∃ t, (read.code (io 0)).Runs s t 10 s.size ∧ t.heap=s.heap ∧
      t.base.extra=s.base.extra ∧ Argument t.base p ∧ Cursor old t ps head := by
  obtain ⟨i,row,ptr,rd,x,y,tail⟩ := cr.unread
  let t := ((((s.put (io 1) (.scalar p.1)).put (io 2) (.scalar p.2)).put (aux 1)
    (row 2)).put (io 0) (.scalar 1)).put (aux 2) (.scalar ps.length)
  have exec : read.exec s=some t := by
    simp [read,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Function.update_of_ne (Ne.symm (sep _ _)),ptr,keep i row rd,x,y,
      show aux (K:=K) 2 ≠ aux 1 by simp [aux],cr.left,Arithmetic.eval,t]
  refine ⟨t,(read.sound (io 0) exec).1,rfl,?_,?_,?_⟩
  · funext j
    change t.reg (Arena.port (Fin.natAdd 9 j))=s.reg (Arena.port (Fin.natAdd 9 j))
    simp [t,Store.put,Function.update_of_ne (private_io _ _),Function.update_of_ne (private_aux _ _)]
  · change t.reg (io 1)=_ ∧ t.reg (io 2)=_
    simp [t,Store.put,sep,Function.update]
  · constructor
    · simpa [t,Store.put,Ne.symm (sep _ _),Function.update] using tail
    · simp [t,Store.put]
    · simpa [t,Store.put,Ne.symm (sep _ _),Function.update] using cr.zero
    · simpa [t,Store.put,Ne.symm (sep _ _),Function.update] using cr.first

end DCH.Primal.Physical.ChartIndex.Growth
