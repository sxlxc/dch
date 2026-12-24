module
public import DCH.Unified.Merger.SplitterFast.Select
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


variable {xs : List Item} {a : Rows} {v : Regs} {c : ProtectedColoring xs.length}
  {m l r h : ℕ} {d e : Node}

theorem rise (g : Ladder xs a h d e) (x : Eval a v L d.w) (y : Eval a v R e.w)
    (red : Red c d.k) (blue : Blue c e.i) :
    Solves xs a v c h (.jump false (L.get parentField) (R.get parentField) L.last (R.get item0Field)) := by
  have lt := lt_of_le_of_lt red.1 blue.1
  cases g with
  | top b => exact (not_lt_of_ge (b.face.ij.trans b.face.jk) lt).elim
  | @lower k d e D E g left right pl pr cl cr =>
    have upL : Eval a v (L.get parentField) D.w := pl ▸ x.field left.face parentField
    have upR : Eval a v (R.get parentField) E.w := pr ▸ y.field right.face parentField
    obtain ⟨_,ij,jk,u⟩ := right.span
    have bound := (Nat.le_add_right _ _).trans u
    exact .jump upL upR (x.last left.face) (y.first right.face)
      (.inr ⟨by simp [Node.w],.climb ⟨g,.inr ⟨_,_,rfl,cl,left,rfl⟩,
        .inr ⟨_,_,rfl,cr,right,rfl⟩⟩,lt,ij.trans (jk.trans bound),red.2,blue.1⟩)

theorem climb_ok (g : Climb xs a h d e l r) (x : Eval a v L d.w) (y : Eval a v R e.w)
    (el : Eval a v A (ptr xs l)) (er : Eval a v B (ptr xs r))
    (red : Red c l) (blue : Blue c r) : Solves xs a v c h climbPlan := by
  obtain ⟨⟨u,ub,left⟩,w,right⟩ := g.path.edges
  obtain ⟨_,_,rb,mg⟩ := g.bounds
  have ml := levelMargin left ub
  have mr := levelMargin right le_rfl
  have di := left.face.ij.trans left.face.jk
  have ek := right.face.ij.trans right.face.jk
  have db := di.trans (((Nat.le_add_right _ _).trans left.right.span).trans ub)
  apply select_ok left x ub (by omega : h+h ≤ 2*h) ml
  · intro i
    have first := x.field left.face child0Field
    rcases g.left with ⟨rfl,rfl⟩|⟨k,j,rfl,link,b,rfl⟩
    · have z := left.left
      rw [Segment] at z
      rw [z.1] at first
      refine .jump first.backNil .nil el (x.first left.face) (.inl ⟨rfl,fun n hit => ?_⟩)
      have := hit.real
      unfold ProtectedColoring.Uncolored at hit
      have := i.2
      omega
    · rw [link] at first
      exact goDown (first.back b.face) el (x.first left.face) b.right red i db
        (by omega : k+1+k ≤ 2*(k+1)) (by unfold Margin at *;omega)
  intro k
  apply select_ok right y le_rfl (by omega : h+h ≤ 2*h) mr
  · exact rise g.path x y k
  intro j
  have last := y.back right.face
  rcases g.right with ⟨rfl,rfl⟩|⟨k,t,rfl,link,b,rfl⟩
  · have z := right.right
    rw [Segment] at z
    rw [z.1] at last
    refine .jump (.get last (.inl ⟨rfl,rfl⟩)) .nil (y.last right.face) er
      (.inl ⟨rfl,fun n hit => ?_⟩)
    have := hit.real
    unfold ProtectedColoring.Uncolored at hit
    have := j.1
    omega
  · rw [link] at last
    exact goDown (last.field b.face _) (y.last right.face) er b.left j blue rb
      (by omega : k+1+k ≤ 2*(k+1)) (by unfold Margin at *;omega)

theorem round_ok (g : Active xs a v c m l r) :
    ∃ b, v 6 = mode b ∧ Solves xs a v c m (barriers (if b then downPlan else climbPlan)) := by
  have left : Eval a v A (ptr xs l) := by rw [←g.left];exact .reg (by decide)
  have right : Eval a v B (ptr xs r) := by rw [←g.right];exact .reg (by decide)
  have main : ∃ b, v 6 = mode b ∧ (Red c l → Blue c r →
      Solves xs a v c m (if b then downPlan else climbPlan)) := by
    have loc := g.loc
    have x : Eval a v L (v 7) := .reg (by decide)
    have y : Eval a v R (v 8) := .reg (by decide)
    have bound := g.guard.bound
    generalize v 7 = X at loc x
    generalize v 8 = Y at loc y
    generalize v 6 = M at loc ⊢
    cases loc with
    | climb t => exact ⟨false,rfl,climb_ok t x y left right⟩
    | down t dep mg => exact ⟨true,rfl,down_ok t dep mg x left right bound⟩
  obtain ⟨b,eq,body⟩ := main
  obtain ⟨_,nl,nr⟩ := g.bound
  obtain ⟨ord,up,lo,hi⟩ := g.guard
  refine ⟨b,eq,.ask left nl (by simp;omega) (fun red => .ask right nr (by simp;omega)
    (fun h => (not_lt_of_ge h.1 hi).elim) (body red)) (fun h => (not_lt_of_ge lo h.2).elim)⟩
