module

public import DCH.Columns.TreeInsert
public import DCH.Parametric.OnlineTickets
import Mathlib.Tactic

/-! Compare two exact coordinates on the stable payload. Positions 6 and 13
carry the input pair throughout the reversed search path. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


abbrev Key := LineMap.Key

def fields (row : Fin 4 → Word) (p : Key) : Prop :=
  row 0=.scalar (ofLex p).1 ∧ row 1=.scalar (ofLex p).2

def args (x y : Word) (p : Key) : Prop :=
  x=.scalar (ofLex p).1 ∧ y=.scalar (ofLex p).2

def fetch : Code := ops [.read 0 1 1,.read 1 0 2,.read 1 1 3]

def fetched (s : Mem) (a : ℕ) (p : Key) :=
  ((s.put 1 (.ptr a)).put 2 (.scalar (ofLex p).1)).put 3 (.scalar (ofLex p).2)

theorem fetch_exec {s : Mem} {v : Entry} {a dir c l r rec} {p : Key}
    (ptr : s.reg 0=.ptr v.addr) (rd : s.heap.lookup v.addr=some (orientedRow dir c l v r))
    (data : v.data=.ptr a) (words : s.heap.lookup a=some rec) (field : fields rec p) :
    fetch.exec s=some (fetched s a p) := by
  simp [fetch,ops,Script.exec,Atom.exec,ptr,rd,data,words,field.1,field.2,fetched,Store.put]

def test (hit left right : Code) : Code :=
  .branch (.equal 6 2) (.branch (.equal 13 3) hit (.branch (.less 13 3) left right))
    (.branch (.less 6 2) left right)

theorem test_exec (s : Mem) (a : ℕ) (k x : Key) (arg : args (s.reg 6) (s.reg 13) k)
    (hit left right : Code) :
    (test hit left right).exec (fetched s a x)=
      (if k=x then hit else if k<x then left else right).exec (fetched s a x) := by
  have eq : k=x ↔ (ofLex k).1=(ofLex x).1 ∧ (ofLex k).2=(ofLex x).2 :=
    ofLex.injective.eq_iff.symm.trans Prod.ext_iff
  by_cases same : (ofLex k).1=(ofLex x).1
  · simp [test,Script.exec,Comparison.target,fetched,Store.put,arg.1,arg.2,eq,Prod.Lex.lt_iff,same]
    split_ifs <;> rfl
  · simp [test,Script.exec,Comparison.target,fetched,Store.put,arg.1,eq,Prod.Lex.lt_iff,same]
    split_ifs <;> rfl

end DCH.Parametric.Outer.Catalog.TicketTree
