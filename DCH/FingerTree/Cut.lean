module

public import DCH.FingerTree.Fringe
import Mathlib.Tactic

/-! Stop an upward split at the first visit to either extreme. The side
touching that extreme is complete; merge the other fringe into one sibling
of the untouched outer zipper and repair only any resulting overflow. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*} {h : ℕ}

theorem Path.before_of_extreme (p : Path α h) (he : p.extreme .left) : p.before = [] := by
  induction p with
  | top => rfl
  | up l r hs out ih =>
    obtain ⟨hl,ht⟩ := he
    change l = [] at hl
    simp [Path.before,hl,ih ht]

theorem Path.after_of_extreme (p : Path α h) (he : p.extreme .right) : p.after = [] := by
  induction p with
  | top => rfl
  | up l r hs out ih =>
    obtain ⟨hr,ht⟩ := he
    change r = [] at hr
    simp [Path.after,hr,ih ht]

structure LargeSide (s : Side) (p : Path α h) (f : Fringe α h) where
  tree : Cursor α
  visits : ℕ
  items : tree.items = s.adjoin f.items (match s with | .left => p.after | .right => p.before)
  bound : visits + tree.credit ≤ p.credit+f.credit+3*(h-f.depth)+19

/-- Install a nonempty residual fringe into the near end of an exterior
path. The first parent contains another child, so its height can be preserved
without traversing the rest of the path. -/
def finishLarge (s : Side) (p : Path α h) (ext : p.extreme s) (f : Fringe α h) (non : f.root ≠ none) :
    LargeSide s p f := by
  cases hroot : f.root with
  | none => contradiction
  | some old =>
    have hd : f.depth = old.height := by simp [Fringe.depth,hroot]
    have hcredit : f.credit = old.tree.credit := by simp [Fringe.credit,hroot]
    cases p with
    | top =>
      let tree : Cursor α := ⟨old.height,old.tree,.top⟩
      refine ⟨tree,1,?_,?_⟩
      · cases s <;> simp [tree,Cursor.items,Path.fill,Side.adjoin,Fringe.items,hroot,Path.before,Path.after]
      · simp only [tree,Cursor.credit,Path.credit,hcredit]; omega
    | up l r hs out =>
      let ss := match s with | .left => r | .right => l
      have ends := ext.1
      have idx : ss.length = l.length+r.length := by cases s <;> simp_all [ss]
      have hn : ss ≠ [] := by intro hh; rw [hh,List.length_nil] at idx; omega
      let z := fringeStep s.other ss (by omega) f
      have hhi := z.reaches hn
      have hup := z.out.depth_le
      have hpot := z.bound
      have hz := z.positive non
      cases hzroot : z.out.root with
      | none => contradiction
      | some a =>
        have ha : z.out.depth = a.height := by simp [Fringe.depth,hzroot]
        have hab : z.out.credit = a.tree.credit := by simp [Fringe.credit,hzroot]
        have hitems : a.tree.items = s.other.adjoin (ss.flatMap Tree.items) f.items := by
          simpa [Fringe.items,hzroot] using z.items
        have hgoal : out.fill a.tree.items = s.adjoin f.items
            (match s with | .left => (Path.up l r hs out).after | .right => (Path.up l r hs out).before) := by
          rw [hitems]
          cases s with
          | left =>
            change l = [] at ends
            simp [ss,Side.other,Side.adjoin,Path.fill_eq,out.before_of_extreme ext.2,
              List.append_assoc,Path.after]
          | right =>
            simp [ss,Side.other,Side.adjoin,Path.fill_eq,out.after_of_extreme ext.2,
              List.append_assoc,Path.before]
        have pcs : (ss.map Tree.credit).sum = (l.map Tree.credit).sum+(r.map Tree.credit).sum := by
          cases s <;> simp_all [ss]
        by_cases eq : a.height = h+1
        · let t : Tree α (h+1) := eq ▸ a.tree
          let cur : Cursor α := ⟨h+1,t,out⟩
          refine ⟨cur,z.visits+1,?_,?_⟩
          · change out.fill t.items = _
            exact (congrArg out.fill (Tree.castItems eq a.tree)).trans hgoal
          · have ht : t.credit = a.tree.credit := Tree.castCredit eq a.tree
            change z.visits+1+(out.credit+t.credit) ≤ _
            simp only [Path.credit]
            omega
        · have heq : a.height = h := by omega
          let child : Tree α h := heq ▸ a.tree
          let fix := repair out child
          /- The underflow repair uses at most eleven amortized frame visits. -/
          refine ⟨fix.val.1,z.visits+fix.val.2,?_,?_⟩
          · exact fix.property.1.trans ((congrArg out.fill (Tree.castItems heq a.tree)).trans hgoal)
          · have hp := fix.property.2
            have ht : child.credit = a.tree.credit := Tree.castCredit heq a.tree
            simp only [Path.credit]
            omega

end DCH.FingerTree
