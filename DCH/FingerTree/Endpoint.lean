module

public import DCH.FingerTree.Join
import Mathlib.Tactic

/-! Construct a certified extreme leaf zipper from any concrete tree root.
One descent costs one frame per level. A previously retained endpoint view
can be used by local updates and joins directly. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*} {h : ℕ}

structure ChildAt (side : Side) (cs : List (Tree α h)) where
  before : List (Tree α h)
  child : Tree α h
  after : List (Tree α h)
  items : cs = before++child::after
  endpoint : match side with | .left => before = [] | .right => after = []

def childAt (side : Side) (cs : List (Tree α h)) (hc : cs ≠ []) : ChildAt side cs :=
  match side with
  | .left => ⟨[],cs.head hc,cs.tail,by simp,rfl⟩
  | .right => ⟨cs.dropLast,cs.getLast hc,[],(List.dropLast_append_getLast hc).symm,rfl⟩

structure LeafPath (side : Side) (s : Cursor α) where
  leaf : α
  path : Path α 0
  extreme : path.extreme side
  depth : path.depth = s.path.depth+s.height
  items : path.fill [leaf] = s.items
  credit : path.credit = s.credit

def descendStep (side : Side) (s : Tree α (h+1)) (outer : Path α (h+1))
    (he : outer.extreme side) :
    {z : Cursor α // z.height = h ∧ z.path.extreme side ∧ z.path.depth = outer.depth+1 ∧
      z.items = outer.fill s.items ∧ z.credit = outer.credit+s.credit} := by
  let c := childAt side s.val (by have := s.property.1; intro h; simp [h] at *)
  have hl := congrArg List.length c.items
  have hs := s.property
  simp only [List.length_append,List.length_cons] at hl
  let p := Path.up c.before c.after (by omega) outer
  refine ⟨⟨h,c.child,p⟩,rfl,⟨c.endpoint,he⟩,rfl,?_,?_⟩
  · change outer.fill _ = outer.fill (s.val.flatMap Tree.items)
    have hh := congrArg (List.flatMap Tree.items) c.items
    simp only [List.flatMap_append,List.flatMap_cons] at hh
    apply congrArg (outer.fill)
    simpa [List.append_assoc] using hh.symm
  · change degreeCredit (c.before.length+c.after.length+1) + (c.before.map Tree.credit).sum +
      (c.after.map Tree.credit).sum + outer.credit + c.child.credit =
      outer.credit+(degreeCredit s.val.length+(s.val.map Tree.credit).sum)
    have hp := congrArg (fun cs : List (Tree α h) => (cs.map Tree.credit).sum) c.items
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hp
    have hd : c.before.length+c.after.length+1 = s.val.length := by omega
    rw [hd]
    omega

/-- Follow the `side` child at every level. The depth index is the exact
number of downward steps. -/
def toLeaf (side : Side) : (s : Cursor α) → s.path.extreme side → LeafPath side s
  | ⟨0,x,p⟩,he => ⟨x,p,he,rfl,rfl,by simp [Cursor.credit,Tree.credit]⟩
  | ⟨h+1,root,path⟩,he =>
    let z := descendStep side root path he
    let r := toLeaf side z.val z.property.2.1
    ⟨r.leaf,r.path,r.extreme,by
        have hd := r.depth
        have hp := z.property.2.2.1
        have hz := z.property.1
        change r.path.depth = path.depth+(h+1)
        omega,r.items.trans z.property.2.2.2.1,r.credit.trans z.property.2.2.2.2⟩
termination_by s _ => s.height
decreasing_by all_goals exact ((descendStep side root path he).property.1).trans_lt (Nat.lt_succ_self h)

def EndView.ofRoot (side : Side) (s : Tree α h) : EndView α side :=
  let c : Cursor α := ⟨h,s,.top⟩
  let z := toLeaf side c True.intro
  ⟨h,s,z.leaf,z.path,z.extreme,z.depth.trans (Nat.zero_add _),z.items,
    z.credit.trans (Nat.zero_add _)⟩

end DCH.FingerTree
