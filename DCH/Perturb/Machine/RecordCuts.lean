module

public import DCH.Perturb.Machine.Directory
public import DCH.Parametric.RecordComparison
import Mathlib.Tactic

/-! Specialize the native comparator to the hierarchy's actual record keys.
A pair of separators has four leaf slots and at most eight endpoint rows.
The program text depends only on the leaf and separator constructors. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.Physical
open PointerMachine Perturb Perturb.Sparse.Physical.Template
open Perturb.Sparse.Physical.Template.Workspace
open scoped Classical

def first : Cut → Key | .key k | .separator k _ => k
def second : Cut → Key | .key k => k | .separator _ k => k
def leaves (a b : Cut) : Fin 4→Key := ![first a,second a,first b,second b]

def oneKind (i : Fin 4) : Key → Keys.Kind 8
  | .bottom => .bottom
  | .top => .top
  | .zero => .zero
  | .crossing _ _ _ => .crossing (Fin.castAdd 4 i) (Fin.natAdd 4 i)

def kinds (a b : Cut) : Fin 8→Keys.Kind 8 := Fin.addCases (m:=4) (n:=4) (motive:=fun _ => Keys.Kind 8) (fun i => oneKind i (leaves a b i)) (fun _ : Fin 4 => .zero)

def which (u v : Fin 8) : Cut→Keys.Cut 8
  | .key _ => .key u
  | .separator _ _ => .separator u v

def ends (defaultRow : Row) : Key→Row×Row
  | .crossing a b _ => (a,b)
  | _ => (defaultRow,defaultRow)

def endpoints (a b : Cut) (fallback : Row) : Fin 8→Row :=
  Fin.addCases (m:=4) (n:=4) (motive:=fun _ => Row) (fun i => (ends fallback (leaves a b i)).1) (fun i : Fin 4 => (ends fallback (leaves a b i)).2)

def operands (a b : Cut) (fallback : Row) : Operands 8 :=
  ⟨fun i => (endpoints a b fallback i).point,fun i => (endpoints a b fallback i).exponent,fun _ => 0⟩

private theorem input_atom (a b : Cut) (fallback : Row) (i : Fin 4) :
    let r := operands a b fallback
    let k := kinds a b (Fin.castAdd 4 i)
    ∃ v : k.valid r, k.atom r v=(leaves a b i).logical.atom := by
  cases h : leaves a b i with
  | bottom | top | zero => simp only [kinds,Fin.addCases_left,h,oneKind];exact ⟨trivial,rfl⟩
  | crossing l t inc =>
    simp only [kinds,Fin.addCases_left,h,oneKind]
    have ok : (Keys.Kind.crossing (Fin.castAdd 4 i) (Fin.natAdd 4 i)).valid (operands a b fallback) := by
      simpa only [Keys.Kind.valid,operands,endpoints,Fin.addCases_left,Fin.addCases_right,h,ends] using inc
    exact ⟨ok,by simp only [Keys.Kind.atom,operands,endpoints,Fin.addCases_left,Fin.addCases_right,h,ends,Key.logical,Leaf.atom]⟩

theorem valid (a b : Cut) (fallback : Row) (i : Fin 8) : (kinds a b i).valid (operands a b fallback) := by
  refine Fin.addCases (m:=4) (n:=4) (motive:=fun x => (kinds a b x).valid (operands a b fallback)) (fun j => ?_) (fun j => ?_) i
  · exact (input_atom a b fallback j).choose
  · simp only [kinds,Fin.addCases_right,Keys.Kind.valid]

private theorem atom_at (a b : Cut) (fallback : Row) (i : Fin 4) :
    (kinds a b (Fin.castAdd 4 i)).atom (operands a b fallback) (valid ..)=(leaves a b i).logical.atom :=
  (input_atom a b fallback i).choose_spec

theorem represents (a b : Cut) (fallback : Row) :
    (which 0 1 a).logical (kinds a b) (operands a b fallback) (valid a b fallback)=a.logical ∧
    (which 2 3 b).logical (kinds a b) (operands a b fallback) (valid a b fallback)=b.logical := by
  have h0 := atom_at a b fallback 0
  have h1 := atom_at a b fallback 1
  have h2 := atom_at a b fallback 2
  have h3 := atom_at a b fallback 3
  constructor
  · cases a with
    | key _ => exact congrArg Symbolic.Coord.key h0
    | separator _ _ => exact congrArg₂ Symbolic.Coord.separator h0 h1
  · cases b with
    | key _ => exact congrArg Symbolic.Coord.key h2
    | separator _ _ => exact congrArg₂ Symbolic.Coord.separator h2 h3

private theorem leaf_valid (a b : Cut) (tag : Point→ℕ) (va : ∀ r∈a.origin,r.Valid tag) (vb : ∀ r∈b.origin,r.Valid tag)
    (i : Fin 4) : ∀ r∈(leaves a b i).origin,r.Valid tag := by
  have part (c : Cut) (ok : ∀ r∈c.origin,r.Valid tag) :
      (∀ r∈(first c).origin,r.Valid tag) ∧ ∀ r∈(second c).origin,r.Valid tag := by
    cases c with
    | key k => exact ⟨ok,ok⟩
    | separator k t => exact ⟨fun r m => ok r (List.mem_append_left _ m),fun r m => ok r (List.mem_append_right _ m)⟩
  fin_cases i
  · exact (part a va).1
  · exact (part a va).2
  · exact (part b vb).1
  · exact (part b vb).2

theorem powers_ok (a b : Cut) (fallback : Row) (tag : Point→ℕ) (fb : fallback.Valid tag)
    (va : ∀ r∈a.origin,r.Valid tag) (vb : ∀ r∈b.origin,r.Valid tag) (i : Fin 8) :
    (operands a b fallback).power i=serialExponent 3 (tag ((operands a b fallback).point i)) := by
  have side (j : Fin 4) : ((ends fallback (leaves a b j)).1.Valid tag) ∧ ((ends fallback (leaves a b j)).2.Valid tag) := by
    have ok := leaf_valid a b tag va vb j
    cases h : leaves a b j with
    | bottom | top | zero => exact ⟨fb,fb⟩
    | crossing x y inc =>
      rw [h] at ok
      exact ⟨ok x (by simp [Key.origin]),ok y (by simp [Key.origin])⟩
  refine Fin.addCases (m:=4) (n:=4) (motive:=fun x => (operands a b fallback).power x=serialExponent 3 (tag ((operands a b fallback).point x))) (fun j => ?_) (fun j => ?_) i
  · simpa only [operands,endpoints,Fin.addCases_left,Symbolic.powers] using (side j).1.2
  · simpa only [operands,endpoints,Fin.addCases_right,Symbolic.powers] using (side j).2.2

def finalTest (a b : Cut) := Keys.predicate (kinds a b) (which 0 1 a) (which 2 3 b)
def initialTests (a b : Cut) := Keys.pretests (kinds a b)
def nativeCode (a b : Cut) (paths : Fin (arity 8)→Binding A F) := composite (initialTests a b) (finalTest a b) paths
def clock (a b : Cut) (paths : Fin (arity 8)→Binding A F) := compositeClock (initialTests a b) (finalTest a b) paths

private theorem bounded (a : Cut) : a.logical.Bounded 3 := by
  cases a with
  | key v => exact v.logical.bound
  | separator v w => exact ⟨v.logical.bound,w.logical.bound⟩

/-- On the recorded input, the returned scalar is exactly the ordering used
by the hierarchy's measured comparator, even on equality. The finite
routine dereferences the supplied row paths and preserves the external heap. -/
theorem comparator (a b : Cut) (fallback : Row) (tag : Point→ℕ) (fb : fallback.Valid tag)
    (va : ∀ r∈a.origin,r.Valid tag) (vb : ∀ r∈b.origin,r.Valid tag)
    (paths : Fin (arity 8)→Binding A F) (s : PointerMachine.Store (extent (initialTests a b) (finalTest a b)+(A+8)) F)
    (read : ∀ i,(paths i).value (external s) s.heap=some (.scalar ((operands a b fallback).values i))) :
    ∃ t,(nativeCode a b paths).Runs s t (clock a b paths) s.size ∧ t.heap=s.heap ∧ external t=external s ∧
      t.reg (output _ _ ((one_lt (finalTest a b)).trans_le (le_max_left ..)))=.scalar (Perturb.Sparse.Physical.encode (evaluate a b).ret) := by
  obtain ⟨t,o,run,he,regs,answer,actual⟩ := Keys.compare (kinds a b) (which 0 1 a) (which 2 3 b) (operands a b fallback)
    tag (valid a b fallback) (powers_ok a b fallback tag fb va vb) paths s read
  obtain ⟨al,bl⟩ := represents a b fallback
  rw [al,bl] at actual
  have same := sign_unique actual (Symbolic.compare_spec (bounded a) (bounded b) tag).2
  have align := congrArg Cslib.Algorithms.Lean.TimeM.ret (test_ok tag a b va vb)
  exact ⟨t,run,he,regs,answer.trans (congrArg (fun k => Word.scalar (Perturb.Sparse.Physical.encode k))
    (same.trans (align.symm.trans (evaluate_cost a b).1.symm)))⟩

theorem uniform (paths : Fin (arity 8)→Binding A F) : ∃ C : ℕ, ∀ a b,clock a b paths≤C := by
  obtain ⟨C,h⟩ := Keys.bound 8 paths
  exact ⟨C,fun a b => h _ _ _⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.Physical
