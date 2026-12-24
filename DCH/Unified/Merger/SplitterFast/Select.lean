module
public import DCH.Unified.Merger.SplitterFast.Plan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


/-- First compare the middle separator. The second comparison selects one of
the four gaps, or terminates immediately on a protected or uncolored item. -/
def select (x : Expr) (before after : Plan) : Plan :=
  .ask false x.mid
    (.ask false x.last after (descend (x.get child2Field) x.mid x.last))
    (.ask false (x.get item0Field) (descend (x.get child1Field) (x.get item0Field) x.mid) before)

def L := Expr.reg 7
def R := Expr.reg 8
def A := Expr.reg 9
def B := Expr.reg 10

def downPlan := select L (descend (L.get child0Field) A (L.get item0Field))
  (descend L.back L.last B)
def climbPlan := select L (descend (L.get child0Field).back A (L.get item0Field))
  (select R (.jump false (L.get parentField) (R.get parentField) L.last (R.get item0Field))
    (descend (R.back.get child0Field) R.last B))

def barriers (p : Plan) : Plan := .ask false A (.ask true B p p) p

variable {xs : List Item} {a : Rows} {v : Regs} {c : ProtectedColoring xs.length}
  {m l r h t : ℕ} {d : Node} {x : Expr} {before after : Plan}

theorem select_ok (g : Branch xs a h l r d) (read : Eval a v x d.w)
    (bound : r ≤ xs.length+1) (depth : m+h ≤ 2*t) (margin : Margin xs.length t d.i d.k)
    (first : Blue c d.i → Solves xs a v c m before)
    (last : Red c d.k → Solves xs a v c m after) :
    Solves xs a v c m (select x before after) := by
  obtain ⟨lo,ij,jk,hi⟩ := g.span
  have := Nat.two_pow_pos h
  refine .ask (read.mid g.face) (margin.near ij jk (by omega)) (.inl (by omega)) ?_ ?_
  · intro j
    refine .ask (read.last g.face) (margin.near (ij.trans jk) le_rfl (by omega))
      (.inl (by omega)) last ?_
    intro k
    have lt := lt_of_le_of_lt j.1 k.1
    exact goDown (read.field g.face _) (read.mid g.face) (read.last g.face)
      (g.innerR lt) j k (by omega) depth (margin.sub ij le_rfl)
  · intro j
    refine .ask (read.first g.face) (margin.near le_rfl (ij.trans jk) (by omega))
      (.inl (by omega)) ?_ first
    intro i
    have lt := lt_of_le_of_lt i.1 j.1
    exact goDown (read.field g.face _) (read.first g.face) (read.mid g.face)
      (g.innerL lt) i j (by omega) depth (margin.sub le_rfl jk)

theorem down_ok {w p : Word} (g : Segment xs a (h+1) l r w p) (dep : m+h ≤ 2*t)
    (margin : Margin xs.length t l r) (ex : Eval a v L w)
    (el : Eval a v A (ptr xs l)) (er : Eval a v B (ptr xs r))
    (bound : r ≤ xs.length+1) (red : Red c l) (blue : Blue c r) :
    Solves xs a v c m downPlan := by
  obtain ⟨d,rfl,_,b⟩ := g.view
  obtain ⟨lo,ij,jk,hi⟩ := b.span
  have li := (Nat.le_add_right _ _).trans lo
  have kr := (Nat.le_add_right _ _).trans hi
  apply select_ok b ex bound dep (margin.sub (by omega) (by omega))
  · intro i
    exact goDown (ex.field b.face _) el (ex.first b.face) b.left red i (by omega)
      dep (margin.sub le_rfl (by omega))
  · intro k
    exact goDown (ex.back b.face) (ex.last b.face) er b.right k blue bound
      dep (margin.sub (by omega) le_rfl)

theorem levelMargin (b : Branch xs a h l r d) (bound : r ≤ xs.length+1) :
    Margin xs.length h d.i d.k := by
  obtain ⟨lo,_,_,hi⟩ := b.span
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le h 1)
  exact .inr (by omega)
