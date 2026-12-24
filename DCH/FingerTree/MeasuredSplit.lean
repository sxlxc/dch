module

public import DCH.FingerTree.Cut
import Mathlib.Tactic

/-! The smaller-side bound for the concrete balanced-tree split.
Node visits include both fringe grafts and the underflow repair of the
larger tree. The same occupancy potential pays for insertions and deletions. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*} {h : ℕ} {p : Path α h}

def Fringe.cursor (f : Fringe α h) (hn : f.root ≠ none) : Cursor α :=
  let r := f.root.get (Option.isSome_iff_ne_none.mpr hn)
  ⟨r.height,r.tree,.top⟩

theorem Fringe.cursor_spec (f : Fringe α h) (hn : f.root ≠ none) :
    (f.cursor hn).items = f.items ∧ (f.cursor hn).credit = f.credit := by
  obtain ⟨root,height⟩ := f
  cases root with
  | none => contradiction
  | some r => simp [cursor,Cursor.items,Cursor.credit,Path.fill,Path.credit,Fringe.items,Fringe.credit]

structure CutResult (m : Marked p) (a b : Fringe α h) where
  left : Cursor α
  right : Cursor α
  visits : ℕ
  leftItems : left.items = p.before++a.items
  rightItems : right.items = b.items++p.after
  bound : visits+left.credit+right.credit+3*a.depth+3*b.depth ≤
    p.credit+a.credit+b.credit+6*h+15*cutHeight m+20

def cutLeft (m : Marked p) (a b : Fringe α h) (ha : a.root ≠ none) (hb : b.root ≠ none)
    (he : p.extreme .left) : CutResult m a b := by
  let r := finishLarge .left p he b hb
  have ⟨hc,hp⟩ := a.cursor_spec ha
  refine ⟨a.cursor ha,r.tree,r.visits+1,by rw [p.before_of_extreme he,List.nil_append]; exact hc,r.items,?_⟩
  have bb := r.bound
  have := b.depth_le
  have := a.depth_le
  omega

def cutRight (m : Marked p) (a b : Fringe α h) (ha : a.root ≠ none) (hb : b.root ≠ none)
    (he : p.extreme .right) : CutResult m a b := by
  let r := finishLarge .right p he a ha
  have ⟨hc,hp⟩ := b.cursor_spec hb
  refine ⟨r.tree,b.cursor hb,r.visits+1,r.items,by rw [p.after_of_extreme he,List.append_nil]; exact hc,?_⟩
  have bb := r.bound
  have := b.depth_le
  have := a.depth_le
  omega

def recurseCut (l r : List (Tree α h)) (hs : 1 ≤ l.length+r.length ∧ l.length+r.length ≤ 3)
    (out : Path α (h+1)) (m : Marked out) (mb : Marked (Path.up l r hs out))
    (step : cutHeight mb = cutHeight m+1)
    (a b : Fringe α h) (ha : a.root ≠ none) (hb : b.root ≠ none)
    (next : ∀ (x y : Fringe α (h+1)), x.root ≠ none → y.root ≠ none → CutResult m x y) :
    CutResult mb a b := by
  let x := fringeStep .left l (by omega) a
  let y := fringeStep .right r (by omega) b
  let z := next x.out y.out (x.positive ha) (y.positive hb)
  refine ⟨z.left,z.right,x.visits+y.visits+z.visits+1,z.leftItems.trans ?_,z.rightItems.trans ?_,?_⟩
  · rw [x.items]; simp [Side.adjoin,Path.before,List.append_assoc]
  · rw [y.items]; simp [Side.adjoin,Path.after,List.append_assoc]
  · have hz := z.bound
    have hx := x.bound
    have hy := y.bound
    simp only [Path.credit,step]
    omega

/-- Only the null tests on the stored links decide whether to stop.
Building a Marked path from scratch is unnecessary when links are present. -/
def cut {h : ℕ} {p : Path α h} (m : Marked p) (a b : Fringe α h)
    (ha : a.root ≠ none) (hb : b.root ≠ none) : CutResult m a b :=
  match m with
  | .top => cutLeft .top a b ha hb True.intro
  | .up (l := l) (r := r) (hs := hs) (out := out) outer left right hl hr =>
    let mb := Marked.up outer left right hl hr
    if le : left then cutLeft mb a b ha hb (hl.mp le)
    else if ri : right then cutRight mb a b ha hb (hr.mp ri)
    else recurseCut l r hs out outer mb (by simp [mb,cutHeight,le,ri]) a b ha hb (cut outer)

/-- Theorem 20's whole-tree split charge on the marked zipper representation,
with the leaf duplicated as required by the splitter API. -/
def fingerSplit (p : Path α 0) (m : Marked p) (x : α) :
    {r : Cursor α × Cursor α × ℕ //
      r.1.items = p.before++[x] ∧ r.2.1.items = x::p.after ∧
      r.2.2+r.1.credit+r.2.1.credit ≤ p.credit+
        15*(min p.before.length p.after.length).log2+35} :=
  let f : Fringe α 0 := ⟨some ⟨0,.leaf x⟩,by simp⟩
  let z := cut m f f (by simp [f]) (by simp [f])
  ⟨(z.left,z.right,z.visits),z.leftItems,z.rightItems,by
    have bound := z.bound
    have hn := leafCutHeight p m
    change z.visits + z.left.credit + z.right.credit ≤ _
    change z.visits + z.left.credit + z.right.credit + 3*0 + 3*0 ≤
      p.credit+0+0+6*0+15*cutHeight m+20 at bound
    omega⟩

end DCH.FingerTree
