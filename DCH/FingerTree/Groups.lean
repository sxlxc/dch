module

public import DCH.FingerTree.Parents
import Mathlib.Tactic

/-! A (2,4)-tree repair replaces a consecutive group of parent nodes.
The horizontal and vertical records for this change are generated from the
same ordered child addresses as the zipper's split and underflow repair. -/

@[expose] public section
namespace DCH.FingerTree.Physical
variable {ι : Type*} [DecidableEq ι]

structure Heap (ι : Type*) where
  horizontal : Level.Heap ι
  vertical : Vertical.Heap ι

def addresses (gs : List (Vertical.Group ι)) : List ι := gs.map Prod.fst
def children (gs : List (Vertical.Group ι)) : List ι := gs.flatMap (fun g => g.2.list)

def rewire (m : Heap ι) (prev next : Option ι) (gs : List (Vertical.Group ι)) : Heap ι :=
  ⟨Level.run (Level.edits prev next (addresses gs)) m.horizontal,Vertical.run (Vertical.layout gs) m.vertical⟩

def writes (prev next : Option ι) (gs : List (Vertical.Group ι)) :=
  (Level.edits prev next (addresses gs)).length+(Vertical.layout gs).length

omit [DecidableEq ι] in
theorem writes_le (prev next : Option ι) (gs : List (Vertical.Group ι)) : writes prev next gs ≤ 7*gs.length+2 := by
  have hh := Level.edits_bound prev next (addresses gs)
  have hv := Vertical.writes_bound gs
  simp only [addresses,List.length_map] at hh
  unfold writes addresses
  omega

omit [DecidableEq ι] in
theorem separated_of_unique (gs : List (Vertical.Group ι)) (hn : (addresses gs).Nodup)
    (hs : (children gs).Nodup) : Vertical.Separated gs := by
  have h₁ : gs.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp hn
  have h₂ := (List.pairwise_flatMap.mp hs).2
  exact h₁.and (h₂.imp (fun h x hx hy => h x hx x hy rfl))

structure Correct (m : Heap ι) (left : List ι) (gs : List (Vertical.Group ι)) (right : List ι) : Prop where
  neighbors : Level.Segment m.horizontal none none (left++addresses gs++right)
  families : ∀ g ∈ gs, m.vertical.children g.1 = some g.2 ∧
    ∀ x ∈ g.2.list, m.vertical.parent x = some g.1

theorem rewire_correct (heap : Heap ι) (left old right : List ι) (gs : List (Vertical.Group ι))
    (inc : Level.Segment heap.horizontal none none (left++old++right))
    (uniq : (left++addresses gs++right).Nodup) (childuniq : (children gs).Nodup) :
    Correct (rewire heap left.getLast? right.head? gs) left gs right := by
  refine ⟨Level.spliceSegment _ left old _ right inc uniq,?_⟩
  intro g hg
  exact Vertical.layout_correct gs heap.vertical
    (separated_of_unique gs (List.nodup_append.mp (List.nodup_append.mp uniq).1).2.1 childuniq) hg

omit [DecidableEq ι] in
def childRecord (xs : List ι) (hn : 2 ≤ xs.length ∧ xs.length ≤ 4) :
    {cs : Children ι // cs.list = xs} := by
  match xs with
  | [a,b] => exact ⟨.two a b,rfl⟩
  | [a,b,c] => exact ⟨.three a b c,rfl⟩
  | [a,b,c,d] => exact ⟨.four a b c d,rfl⟩
  | [] | [_] => simp at hn
  | _::_::_::_::_::_ => simp at hn; omega

/-- Use the exact node lists returned by balancing. Each child contributes
only its root address, independently of the size of its represented subtree. -/
def group {α : Type*} {h} (ptr : Tree α h → ι) (parent : ι) (node : Tree α (h+1)) : Vertical.Group ι :=
  (parent,(childRecord (node.val.map ptr) (by simpa using node.property)).val)

omit [DecidableEq ι] in
theorem group_child {α : Type*} {h} (ptr : Tree α h → ι) (parent : ι) (node : Tree α (h+1)) :
    (group ptr parent node).2.list = node.val.map ptr :=
  (childRecord _ _).property

/-- The overflow branch of `grow`. The two fresh parent records hold the
first two and last three child pointers of precisely the five-child list. -/
def overflow {α : Type*} {h} (ptr : Tree α h → ι) (pa pb : ι) (cs : List (Tree α h))
    (hn : cs.length = 5) : List (Vertical.Group ι) :=
  [group ptr pa (Tree.node (cs.take 2) (by simp [hn])),
   group ptr pb (Tree.node (cs.drop 2) (by simp [hn]))]

omit [DecidableEq ι] in
theorem overflow_children {α : Type*} {h} (ptr : Tree α h → ι) (pa pb : ι) (cs : List (Tree α h))
    (hn : cs.length = 5) : children (overflow ptr pa pb cs hn) = cs.map ptr := by
  change (group ptr pa _).2.list ++ ((group ptr pb _).2.list ++ []) = _
  rw [group_child ptr pa _,group_child ptr pb _,List.append_nil]
  change (cs.take 2).map ptr ++ (cs.drop 2).map ptr = cs.map ptr
  rw [← List.map_append,List.take_append_drop]

theorem overflow_rewire {α : Type*} {h} (ptr : Tree α h → ι) (pa pb : ι) (cs : List (Tree α h))
    (hn : cs.length = 5) (heap : Heap ι) (left old right : List ι)
    (inc : Level.Segment heap.horizontal none none (left++old++right))
    (fresh : (left++[pa,pb]++right).Nodup) (childuniq : (cs.map ptr).Nodup) :
    let gs := overflow ptr pa pb cs hn
    Correct (rewire heap left.getLast? right.head? gs) left gs right ∧
      writes left.getLast? right.head? gs ≤ 16 := by
  let gs := overflow ptr pa pb cs hn
  refine ⟨rewire_correct heap left old right gs inc fresh (by rwa [overflow_children]),?_⟩
  exact (writes_le _ _ gs).trans (by change 7*2+2 ≤ 16; decide)

/-- Pair the fresh parent addresses with the exact groups emitted by the
underflow packer. The matching lengths preclude truncated child groups. -/
def assign {α : Type*} {h} (ptr : Tree α h → ι) (ps : List ι) (ns : List (Tree α (h+1))) :=
  List.zipWith (group ptr) ps ns

omit [DecidableEq ι] in
theorem assign_ok {α : Type*} {h} (ptr : Tree α h → ι) (ps : List ι) (ns : List (Tree α (h+1)))
    (hn : ps.length = ns.length) :
    addresses (assign ptr ps ns) = ps ∧ children (assign ptr ps ns) = (ns.flatMap Tree.children).map ptr := by
  induction ps generalizing ns with
  | nil =>
    have he : ns = [] := List.length_eq_zero_iff.mp hn.symm
    subst ns; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    cases ns with
    | nil => simp at hn
    | cons v ns =>
      obtain ⟨ha,hc⟩ := ih ns (by simpa using hn)
      constructor
      · change p :: addresses (assign ptr ps ns) = p :: ps
        rw [ha]
      · change (group ptr p v).2.list ++ children (assign ptr ps ns) = _
        rw [group_child,hc,List.flatMap_cons,List.map_append]; rfl

/-- The terminating redistribution branch of `repair` reuses all the old
child pointers and installs at most four parents, in at most 30 writes. -/
theorem underflow_rewire {α : Type*} {h} (ptr : Tree α h → ι) (ps : List ι) (cs : List (Tree α h))
    (hl : 2*ps.length ≤ cs.length) (hr : cs.length ≤ 4*ps.length) (maxParents : ps.length ≤ 4)
    (heap : Heap ι) (left old right : List ι)
    (inc : Level.Segment heap.horizontal none none (left++old++right))
    (fresh : (left++ps++right).Nodup) (childuniq : (cs.map ptr).Nodup) :
    let ns := pack ps.length cs hl hr
    let gs := assign ptr ps ns.val
    Correct (rewire heap left.getLast? right.head? gs) left gs right ∧
      writes left.getLast? right.head? gs ≤ 30 := by
  let ns := pack ps.length cs hl hr
  let gs := assign ptr ps ns.val
  obtain ⟨ha,hc⟩ := assign_ok ptr ps ns.val ns.property.1.symm
  change addresses gs = ps at ha
  change children gs = (ns.val.flatMap Tree.children).map ptr at hc
  have hsize := congrArg List.length ha
  simp only [addresses,List.length_map] at hsize
  refine ⟨rewire_correct heap left old right gs inc (ha ▸ fresh) ?_,?_⟩
  · rw [hc,ns.property.2.1]
    exact childuniq
  · have := writes_le left.getLast? right.head? gs
    change writes _ _ gs ≤ _
    omega

end DCH.FingerTree.Physical
