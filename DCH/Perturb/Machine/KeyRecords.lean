module

public import DCH.Perturb.Machine.RecordDispatch
import Mathlib.Tactic

/-! A concrete three-field record layout for the shared historical-key
comparator. The two root words are the only caller registers. Header
records point to leaf records, which point to the two immutable endpoints.
A plain key reuses its leaf in both slots. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.Physical.Records
open PointerMachine Perturb Perturb.Sparse.Physical.Template
open Workspace
open scoped Classical

abbrev Path := Binding 2 3
def side : Fin 4→Fin 2 := ![0,0,1,1]
def child : Fin 4→Fin 3 := ![1,2,1,2]
def leaf (i : Fin 4) : Path := .field (.arg (side i)) (child i)
def endpoint : Fin 8→Path := Fin.addCases (m:=4) (n:=4) (motive:=fun _ => Path) (fun i => .field (leaf i) 1) (fun i => .field (leaf i) 2)
def tags : Fin 6→Path := Fin.addCases (m:=4) (n:=2) (motive:=fun _ => Path)
  (fun i => .field (leaf i) 0) (fun i => .field (.arg i) 0)
def paths : Fin (arity 8)→Path := Fin.addCases (fun i => .field (endpoint i) 0)
  (Fin.addCases (fun i => .field (endpoint i) 1) (Fin.addCases (fun i => .field (endpoint i) 2) (fun _ => .const 0)))

def wordAt (s : Entry.Mem 2 3) (addr : ℕ) (f : Fin 3) := (s.heap.lookup addr).map (· f)

structure Stored (a b : Cut) (fallback : Row) (s : Entry.Mem 2 3) where
  head : Fin 2→ℕ
  key : Fin 4→ℕ
  row : Fin 8→ℕ
  rootWord : ∀ i,external s i=.ptr (head i)
  headTag : ∀ i,wordAt s (head i) 0=some (.scalar (![Entry.cutTag a,Entry.cutTag b] i).val)
  headChild : ∀ i,wordAt s (head (side i)) (child i)=some (.ptr (key i))
  keyTag : ∀ i,wordAt s (key i) 0=some (.scalar (Entry.tag (leaves a b i)).val)
  leftRow : ∀ i,wordAt s (key i) 1=some (.ptr (row (Fin.castAdd 4 i)))
  rightRow : ∀ i,wordAt s (key i) 2=some (.ptr (row (Fin.natAdd 4 i)))
  rowX : ∀ i,wordAt s (row i) 0=some (.scalar (endpoints a b fallback i).point.1)
  rowY : ∀ i,wordAt s (row i) 1=some (.scalar (endpoints a b fallback i).point.2)
  rowPower : ∀ i,wordAt s (row i) 2=some (.scalar (endpoints a b fallback i).exponent)

private theorem dereference {s : Entry.Mem 2 3} {p : Path} {addr f w}
    (start : p.value (external s) s.heap=some (.ptr addr)) (value : wordAt s addr f=some w) :
    (p.field f).value (external s) s.heap=some w := by
  cases lk : s.heap.lookup addr with
  | none => simp [wordAt,lk] at value
  | some r => simpa [Binding.value,start,lk,wordAt] using (by simpa only [wordAt,lk,Option.map_some] using value : some (r f)=some w)

theorem Stored.ready {a b : Cut} {fallback : Row} {s : Entry.Mem 2 3} (mem : Stored a b fallback s) :
    (∀ i,(tags i).value (external s) s.heap=some (.scalar (Entry.mode a b i).val)) ∧
    ∀ i,(paths i).value (external s) s.heap=some (.scalar ((operands a b fallback).values i)) := by
  have root (i) : (Binding.arg i : Path).value (external s) s.heap=some (.ptr (mem.head i)) := congrArg some (mem.rootWord i)
  have leaves' (i) : (leaf i).value (external s) s.heap=some (.ptr (mem.key i)) := dereference (root _) (mem.headChild i)
  have rows (i : Fin 8) : (endpoint i).value (external s) s.heap=some (.ptr (mem.row i)) := by
    refine Fin.addCases (m:=4) (n:=4) (motive:=fun j => (endpoint j).value (external s) s.heap=some (.ptr (mem.row j))) (fun j => ?_) (fun j => ?_) i
    · simpa only [endpoint,Fin.addCases_left] using dereference (leaves' j) (mem.leftRow j)
    · simpa only [endpoint,Fin.addCases_right] using dereference (leaves' j) (mem.rightRow j)
  constructor
  · intro i
    refine Fin.addCases (m:=4) (n:=2) (motive:=fun j => (tags j).value (external s) s.heap=some (.scalar (Entry.mode a b j).val)) (fun j => ?_) (fun j => ?_) i
    · simpa only [tags,Entry.mode,Fin.addCases_left] using dereference (leaves' j) (mem.keyTag j)
    · simpa only [tags,Entry.mode,Fin.addCases_right] using dereference (root j) (mem.headTag j)
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [paths,Operands.values,Fin.addCases_left,operands] using dereference (rows j) (mem.rowX j)
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa only [paths,Operands.values,Fin.addCases_left,Fin.addCases_right,operands] using dereference (rows k) (mem.rowY k)
      · refine Fin.addCases (fun n => ?_) (fun n => ?_) k
        · simpa only [paths,Operands.values,Fin.addCases_left,Fin.addCases_right,operands] using dereference (rows n) (mem.rowPower n)
        · simp only [paths,Operands.values,Fin.addCases_right,operands,Binding.value]

def routine := Entry.routine tags (fun _ => paths)
def clock := Entry.clock tags (fun _ => paths)

/-- One fixed program, independent of the constructors, addresses, or
values of the two actual keys. It reads the three-field records through
their two pointers and returns exactly the hierarchy's ordering. -/
theorem comparator (a b : Cut) (fallback : Row) (tag : Point→ℕ) (fb : fallback.Valid tag)
    (va : ∀ r∈a.origin,r.Valid tag) (vb : ∀ r∈b.origin,r.Valid tag) (s : Entry.Mem 2 3) (mem : Stored a b fallback s) :
    ∃ t,routine.Runs s t clock s.size ∧ t.heap=s.heap ∧ external t=external s ∧
      t.reg (Entry.work 2 1)=.scalar (Perturb.Sparse.Physical.encode (evaluate a b).ret) :=
  Entry.comparator tags (fun _ => paths) a b fallback tag fb va vb s mem.ready.1 mem.ready.2

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.Physical.Records
