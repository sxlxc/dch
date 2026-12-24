module

public import DCH.FingerTree.LevelSplice
public import DCH.FingerTree.Search
import Mathlib.Tactic

/-! Local rewiring of parent pointers and bounded child records after a
redistribution, split or fusion of sibling nodes. Every child of a repaired
node receives the address of its actual new parent. Other records are
preserved. -/

@[expose] public section
namespace DCH.FingerTree.Vertical
variable {ι : Type*} [DecidableEq ι]

structure Heap (ι : Type*) where
  parent : ι → Option ι
  children : ι → Option (Children ι)

inductive Edit (ι : Type*)
  | setParent (child : ι) (parent : Option ι)
  | setChildren (parent : ι) (children : Option (Children ι))

def Edit.apply (e : Edit ι) (m : Heap ι) : Heap ι :=
  match e with
  | .setParent x p => {m with parent := Function.update m.parent x p}
  | .setChildren p xs => {m with children := Function.update m.children p xs}

def run (es : List (Edit ι)) (m : Heap ι) := es.foldl (fun a e => e.apply a) m

theorem run_append (a b : List (Edit ι)) (m : Heap ι) : run (a++b) m = run b (run a m) := by simp [run]

/-- A group is a parent address and its two, three or four child addresses. -/
abbrev Group (ι : Type*) := ι × Children ι

def adoptions (p : ι) (xs : List ι) : List (Edit ι) := xs.map (fun x => .setParent x (some p))

theorem adopt_parent (p : ι) (xs : List ι) (m : Heap ι) (x : ι) :
    (run (adoptions p xs) m).parent x = if x ∈ xs then some p else m.parent x := by
  induction xs generalizing m with
  | nil => simp [adoptions,run]
  | cons a xs ih =>
    change (run (adoptions p xs) (Edit.apply (.setParent a (some p)) m)).parent x = _
    rw [ih]
    by_cases hm : x ∈ xs <;> by_cases he : x = a <;> simp [hm,he,Edit.apply,Function.update_of_ne]

theorem adopt_children (p : ι) (xs : List ι) (m : Heap ι) :
    (run (adoptions p xs) m).children = m.children := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih => exact ih (Edit.apply (.setParent a (some p)) m)

def install (g : Group ι) : List (Edit ι) :=
  .setChildren g.1 (some g.2) :: adoptions g.1 g.2.list

def layout (groups : List (Group ι)) := groups.flatMap install

omit [DecidableEq ι] in
theorem writes_bound (gs : List (Group ι)) : (layout gs).length ≤ 5*gs.length := by
  induction gs with
  | nil => simp [layout]
  | cons g gs ih =>
    have h : (install g).length ≤ 5 := by
      obtain ⟨p,c⟩ := g
      cases c <;> simp [install,adoptions,Children.list]
    change ((install g)++layout gs).length ≤ _
    simp only [List.length_append,List.length_cons]
    omega

theorem install_parent (g : Group ι) (m : Heap ι) (x : ι) :
    (run (install g) m).parent x = if x ∈ g.2.list then some g.1 else m.parent x :=
  adopt_parent _ _ (Edit.apply (.setChildren g.1 (some g.2)) m) _

theorem install_children (g : Group ι) (m : Heap ι) (x : ι) :
    (run (install g) m).children x = if x = g.1 then some g.2 else m.children x := by
  change (run (adoptions g.1 g.2.list) _).children x = _
  rw [adopt_children]
  by_cases he : x = g.1 <;> simp [he,Edit.apply,Function.update_of_ne]

theorem Layout.parent_other (gs : List (Group ι)) (m : Heap ι) (x : ι)
    (h : ∀ g ∈ gs, x ∉ g.2.list) : (run (layout gs) m).parent x = m.parent x := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    change (run (install g ++ layout gs) m).parent x = _
    rw [run_append,ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha)),install_parent]
    simp [h g (by simp)]

theorem Layout.children_other (gs : List (Group ι)) (m : Heap ι) (x : ι)
    (h : ∀ g ∈ gs, x ≠ g.1) : (run (layout gs) m).children x = m.children x := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    change (run (install g ++ layout gs) m).children x = _
    rw [run_append,ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha)),install_children]
    simp [h g (by simp)]

/-- Subgroups have distinct parent addresses and partition the child block. -/
def Separated (gs : List (Group ι)) :=
  gs.Pairwise (fun a b => a.1 ≠ b.1 ∧ ∀ x ∈ a.2.list, x ∉ b.2.list)

theorem layout_correct (gs : List (Group ι)) (m : Heap ι) (hs : Separated gs)
    {g : Group ι} (hg : g ∈ gs) :
    (run (layout gs) m).children g.1 = some g.2 ∧
      ∀ x ∈ g.2.list, (run (layout gs) m).parent x = some g.1 := by
  induction gs generalizing m with
  | nil => contradiction
  | cons a gs ih =>
    obtain ⟨hsep,ht⟩ := List.pairwise_cons.mp hs
    change (run (install a ++ layout gs) m).children g.1 = _ ∧ _
    rw [run_append]
    rcases List.mem_cons.mp hg with rfl | hh
    · refine ⟨?_,?_⟩
      · rw [Layout.children_other _ _ _ (fun v hv => (hsep v hv).1),install_children,ite_eq_left rfl]
      · intro x hx
        change (run (install g ++ layout gs) m).parent x = _
        rw [run_append,Layout.parent_other _ _ _ (fun v hv => (hsep v hv).2 x hx),install_parent,ite_eq_left hx]
    · obtain ⟨hc,hp⟩ := ih (run (install a) m) ht hh
      refine ⟨hc,?_⟩
      intro x hx
      change (run (install a ++ layout gs) m).parent x = _
      rw [run_append]; exact hp x hx

end DCH.FingerTree.Vertical
