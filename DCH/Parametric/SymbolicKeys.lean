module

public import DCH.Parametric.SymbolicClock
import Mathlib.Tactic

/-! Finite read support for every bounded-depth perturbation comparison.
Assigning a ticket to a new line leaves both the outcome and the actual
sparse-arithmetic clock unchanged on all previously generated keys. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.Support
open Perturb Perturb.Sparse Cslib.Algorithms.Lean
open scoped Classical

def expr (S : Set Point) : Expr→Prop
  | .scalar _ => True
  | .ordinate p => p∈S
  | .add a b | .mul a b => expr S a ∧ expr S b

def frac (S : Set Point) (f : Fraction) := expr S f.num ∧ expr S f.den
def atom (S : Set Point) : Atom→Prop | .bottom | .top => True | .finite a => expr S a
def coord (S : Set Point) : Coord→Prop | .key a => atom S a | .separator a b => atom S a ∧ atom S b

def leaf (S : Set Point) : Leaf→Prop
  | .zero | .bottom | .top => True
  | .crossing e => e.left∈S ∧ e.right∈S

theorem leaf_atom {S : Set Point} {k : Leaf} (h : leaf S k) : atom S k.atom := by
  cases k with
  | zero | bottom | top => trivial
  | crossing e => exact ⟨⟨h.2,trivial,h.1⟩,trivial⟩

theorem expand {S : Set Point} {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) (e : Expr) (ok : expr S e) :
    e.expand old=e.expand new_ := by
  induction e with
  | scalar => rfl
  | ordinate p => simp only [Expr.expand,same p ok]
  | add a b ia ib => simp only [Expr.expand,ia ok.1,ib ok.2]
  | mul a b ia ib => simp only [Expr.expand,ia ok.1,ib ok.2]

theorem test {S : Set Point} {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) (e : Expr) (ok : expr S e) :
    sign old e=sign new_ e := by simp only [sign,Expr.compare,expand same e ok]

theorem atom_form {S : Set Point} {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) (a : Atom) (ok : atom S a) :
    a.form old=a.form new_ ∧ frac S (a.form old).ret := by
  cases a with
  | bottom | top => exact ⟨rfl,trivial,trivial⟩
  | finite e =>
    refine ⟨by simp only [Atom.form,test same e ok],ok,trivial,?_⟩
    unfold magnitude;split
    · exact ⟨trivial,ok⟩
    · exact ok

theorem coord_form {S : Set Point} {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) (c : Coord) (ok : coord S c) :
    c.form old=c.form new_ ∧ frac S (c.form old).ret := by
  cases c with
  | key a => exact atom_form same a ok
  | separator a b =>
    obtain ⟨ea,na,da⟩ := atom_form same a ok.1
    obtain ⟨eb,nb,db⟩ := atom_form same b ok.2
    exact ⟨by simp only [Coord.form,ea,eb],⟨⟨na,db⟩,nb,da⟩,⟨trivial,da⟩,db⟩

theorem compare_eq {S : Set Point} {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) {a b : Coord}
    (oka : coord S a) (okb : coord S b) : compare old a b=compare new_ a b := by
  obtain ⟨ea,na,da⟩ := coord_form same a oka
  obtain ⟨eb,nb,db⟩ := coord_form same b okb
  have shape : expr S ((a.form old).ret.cross (b.form old).ret) := ⟨⟨na,db⟩,trivial,nb,da⟩
  simp only [compare,←ea,←eb,test same _ shape]

theorem side_eq {S : Set Point} {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) {l h a b : Leaf}
    (lo : leaf S l) (hi : leaf S h) (L : leaf S a) (R : leaf S b) : side old l h a b=side new_ l h a b := by
  have s : coord S (.separator a.atom b.atom) := ⟨leaf_atom L,leaf_atom R⟩
  simp only [side,compare_eq same (a:=.key h.atom) (leaf_atom hi) s,compare_eq same (b:=.key l.atom) s (leaf_atom lo)]

theorem edge_leaf {S : Set Point} {p q : Point} (a : p∈S) (b : q∈S) : leaf S (edge p q) := by
  unfold edge;split
  · exact ⟨a,b⟩
  · split
    · exact ⟨b,a⟩
    · trivial

theorem lower_leaf {S : Set Point} {p : Point} {q : Option Point} (a : p∈S) (b : ∀ x∈q,x∈S) :
    leaf S (lower p q) := by cases q with | none => trivial | some x => exact edge_leaf a (b x rfl)

theorem upper_leaf {S : Set Point} {p : Point} {q : Option Point} (a : p∈S) (b : ∀ x∈q,x∈S) :
    leaf S (upper p q) := by cases q with | none => trivial | some x => exact edge_leaf (b x rfl) a

end DCH.IntervalTree.Sentinels.Symbolic.Support
