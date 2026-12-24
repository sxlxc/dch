module

public import DCH.Kinetic.ThreadSplice

/-! During a balanced search remember the final leaf of the last skipped
left sibling. The resulting pair gives the removed leaf's private address
and the address of the one old forward link that must be changed. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.Threaded

open ChainTree

def focusTree {α} (f : α → Bool) : {h : ℕ} → ChainTree.Tree α h → Option α × α
  | 0, a => (none,a)
  | _+1, t =>
    let pick := choose (fun child => f (last child)) t.children
    let child := focusTree f pick.child
    (child.1.or (pick.outside.before.getLast?.map last),child.2)

theorem contents_last {α h} (xs : List (ChainTree.Tree α h)) :
    (contents xs).getLast? = xs.getLast?.map last := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    change (items a++contents r).getLast? = _
    rw [List.getLast?_append,ih]
    have eq : (items a).getLast? = some (last a) := (level α h).last_ok a
    cases r with
    | nil => simp [eq]
    | cons b r =>
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (List.cons_ne_nil b r))
      simp [eq,hz]

theorem focusTree_spec {α} (f : α → Bool) : ∀ {h} (t : ChainTree.Tree α h),
    ∃ l r, items t = l++findLeaf f t::r ∧ focusTree f t = (l.getLast?,findLeaf f t) := by
  intro h
  induction h with
  | zero => intro a; exact ⟨[],[],rfl,rfl⟩
  | succ h ih =>
    intro t
    let pick := choose (fun x => f (last x)) t.children
    obtain ⟨l,r,data,found⟩ := ih pick.child
    refine ⟨contents pick.outside.before++l,r++contents pick.outside.after_,?_,?_⟩
    · change contents t.children.list = _ ++ findLeaf f pick.child :: _
      rw [pick.equation]
      simp only [contents,List.flatMap_append,List.flatMap_cons,List.append_assoc]
      change _++(items pick.child++_) = _
      rw [data]; simp [List.append_assoc]
    · change ((focusTree f pick.child).1.or _, (focusTree f pick.child).2) = _
      rw [found,List.getLast?_append,contents_last]
      rfl

def focus (s : Tree) (p : Point) := s.map (fun t => focusTree (test p) t.tree)

theorem focus_ok {s : Tree} {l r : List Tag} {v : Tag} (src : sequence s = l++v::r)
    (sorted : Order (sequence s)) : focus s v.point = some (l.getLast?,v) := by
  cases s with
  | none => simp [ChainTree.sequence] at src
  | some t =>
    have found : findLeaf (test v.point) t.tree = v := Option.some.inj (lookup_ok src sorted)
    obtain ⟨a,b,data,mem⟩ := focusTree_spec (test v.point) t.tree
    rw [found] at data mem
    change sequence (some t) = _ at data
    rw [src] at data sorted
    have left := (List.pairwise_append.mp sorted).2.2
    have right := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem (fun h => (left v h v (by simp)).false)
      (fun h => (right v h).false)).mp data
    exact congrArg some mem

end DCH.Kinetic.Threaded
