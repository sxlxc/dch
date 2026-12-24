module

public import DCH.IntervalTree.Cursor
import Mathlib.Tactic

/-! Comparison-guided insertion and reuse of finite real endpoints. An
actual search starts at the root and returns the leaf at which insertPair
performs all necessary splits. No cursor is an input to insertKey. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree

def Path.before {g h} : Path ℝ g h → List ℝ
  | .top l _ _ => l.flatMap leaves
  | .up l _ _ p => p.before ++ l.flatMap leaves

def Path.after {g h} : Path ℝ g h → List ℝ
  | .top _ r _ => r.flatMap leaves
  | .up _ r _ p => r.flatMap leaves ++ p.after

theorem Path.keys_decompose {g h} (p : Path ℝ g h) (ks : List ℝ) :
    p.keys ks = p.before ++ ks ++ p.after := by
  induction p generalizing ks with
  | top => rfl
  | up l r deg p ih => simp [Path.keys,Path.before,Path.after,ih,List.append_assoc]

def Path.surrounds {g h} (p : Path ℝ g h) (x : ℝ) :=
  (∀ z ∈ p.before, z < x) ∧ (∀ z ∈ p.after, x < z)

theorem descend_surrounds {g} (hg : 2 ≤ g) (x : ℝ) {h} (t : Tree ℝ g h) (p : Path ℝ g h)
    (ord : (leaves t).Pairwise (· < ·)) (ok : p.surrounds x) : (descend hg x t p).path.surrounds x := by
  induction h with
  | zero => exact ok
  | succ h ih =>
    let nonempty : t.val ≠ [] := List.ne_nil_of_length_pos (by have := t.property.1; omega)
    let s := seekChild t.val nonempty x
    have parts := seekChild_neighbors hg t.val nonempty x ord
    have selected : s.val ∈ t.val := seekChild_eq t.val nonempty x ▸ List.mem_append_right _ List.mem_cons_self
    rw [descend]
    apply ih _ _ ((List.pairwise_flatMap.mp ord).1 _ selected)
    exact ⟨fun z hz => (List.mem_append.mp hz).elim (ok.1 z) (parts.1 z),
      fun z hz => (List.mem_append.mp hz).elim (parts.2 z) (ok.2 z)⟩

def rootSite {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h)) (deg : 2 ≤ cs.length ∧ cs.length ≤ 2*g) (x : ℝ) :
    LeafSite g :=
  let ne := List.ne_nil_of_length_pos (by omega : 0 < cs.length)
  let s := seekChild cs ne x
  let len := seekChild_degree cs ne x
  descend hg x s.val (.top s.left s.right (by rw [len]; exact deg))

theorem rootSite_closes {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h)) (deg) (x : ℝ) :
    let v := rootSite hg cs deg x
    v.path.close v.key = .node cs deg := by
  unfold rootSite
  dsimp only; rw [descend_closes,Path.close]
  congr 1; exact seekChild_eq _ _ _

theorem rootSite_surrounds {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h)) (deg) (x : ℝ)
    (ord : (cs.flatMap leaves).Pairwise (· < ·)) : (rootSite hg cs deg x).path.surrounds x := by
  let ne := List.ne_nil_of_length_pos (by omega : 0 < cs.length)
  let s := seekChild cs ne x
  have sel : s.val ∈ s.left ++ s.val :: s.right := List.mem_append_right _ List.mem_cons_self
  have selected : s.val ∈ cs := (seekChild_eq cs ne x) ▸ sel
  exact descend_surrounds _ _ _ _ ((List.pairwise_flatMap.mp ord).1 _ selected) (seekChild_neighbors hg cs ne x ord)

def atSite {g} (hg : 2 ≤ g) (v : LeafSite g) (x : ℝ) : Inserted ℝ g :=
  if x = v.key then ⟨v.path.close v.key,[]⟩ else
    if x < v.key then insertPair hg v.path x v.key else insertPair hg v.path v.key x

def insertKey {g} (hg : 2 ≤ g) (x : ℝ) : Root ℝ g → Inserted ℝ g
  | .empty => ⟨.one x,[]⟩
  | .one a =>
    if x = a then ⟨.one a,[]⟩ else
      if x < a then ⟨Root.node (h := 0) [x,a] (by change 2 ≤ 2 ∧ 2 ≤ 2*g; omega),[]⟩
      else ⟨Root.node (h := 0) [a,x] (by change 2 ≤ 2 ∧ 2 ≤ 2*g; omega),[]⟩
  | .node cs deg => atSite hg (rootSite hg cs deg x) x

theorem atSite_step {g} (hg : 2 ≤ g) (v : LeafSite g) (x : ℝ) :
    Insert hg (v.path.close v.key) (atSite hg v x).tree (atSite hg v x).splitHeights := by
  unfold atSite
  split
  · apply Insert.reuse _ v.key
    rw [close_keys v.path (h := 0) (α := ℝ) (v.key : Tree ℝ g 0),Path.keys_decompose]
    simp [leaves]
  · split
    · exact Insert.neighbor _ _ x false
    · exact Insert.neighbor _ _ x true

theorem insertKey_step {g} (hg : 2 ≤ g) (t : Root ℝ g) (x : ℝ) :
    Insert hg t (insertKey hg x t).tree (insertKey hg x t).splitHeights := by
  cases t with
  | empty => exact Insert.first _
  | one a =>
    by_cases eq : x = a
    · simpa [insertKey,eq] using Insert.reuse (hg := hg) (Root.one a) a (by simp [Root.keys])
    · by_cases lt : x < a
      · simpa [insertKey,eq,lt] using Insert.secondLeft (hg := hg) a x
      · simpa [insertKey,eq,lt] using Insert.second (hg := hg) a x
  | node cs deg =>
    have step := atSite_step hg (rootSite hg cs deg x) x
    rwa [rootSite_closes] at step

theorem atSite_correct {g} (hg : 2 ≤ g) (v : LeafSite g) (x : ℝ) (safe : v.path.surrounds x)
    (ord : (v.path.close v.key).keys.Pairwise (· < ·)) :
    (atSite hg v x).tree.keys.Pairwise (· < ·) ∧
      ∀ z, z ∈ (atSite hg v x).tree.keys ↔ z = x ∨ z ∈ (v.path.close v.key).keys := by
  have old : (v.path.close v.key).keys = v.path.before ++ v.key::v.path.after :=
    (close_keys v.path (h := 0) (v.key : Tree ℝ g 0)).trans (by simp [leaves,Path.keys_decompose,List.append_assoc])
  rw [old] at ord ⊢
  obtain ⟨before,after⟩ := safe
  unfold atSite
  split
  next eq =>
    rw [old]; refine ⟨ord,?_⟩; intro z
    simp only [List.mem_append,List.mem_cons,eq]; tauto
  next ne =>
    split
    next lt =>
      have eq := insertPair_keys hg v.path (x : Tree ℝ g 0) v.key
      rw [eq,Path.keys_decompose]
      change (v.path.before ++ [x,v.key] ++ v.path.after).Pairwise (· < ·) ∧ _
      dsimp only [leaves]
      simp only [List.append_assoc,List.cons_append,List.nil_append,List.pairwise_append,List.pairwise_cons,
        List.mem_cons,List.mem_append] at ord ⊢
      grind
    next ge =>
      have eq := insertPair_keys hg v.path (v.key : Tree ℝ g 0) x
      rw [eq,Path.keys_decompose]
      change (v.path.before ++ [v.key,x] ++ v.path.after).Pairwise (· < ·) ∧ _
      dsimp only [leaves]
      simp only [List.append_assoc,List.cons_append,List.nil_append,List.pairwise_append,List.pairwise_cons,
        List.mem_cons,List.mem_append] at ord ⊢
      have lt : v.key < x := lt_of_le_of_ne (le_of_not_gt ge) (Ne.symm ne)
      grind

theorem insertKey_correct {g} (hg : 2 ≤ g) (t : Root ℝ g) (x : ℝ) (ord : t.keys.Pairwise (· < ·)) :
    (insertKey hg x t).tree.keys.Pairwise (· < ·) ∧
       ∀ z, z ∈ (insertKey hg x t).tree.keys ↔ z = x ∨ z ∈ t.keys := by
  cases t with
  | empty => simp [insertKey,Root.keys]
  | one a =>
    by_cases eq : x = a
    · simp [insertKey,eq,Root.keys]
    · by_cases lt : x < a
      · simp only [insertKey,eq,lt,↓reduceIte]
        change [x,a].Pairwise (· < ·) ∧ ∀ z, z ∈ [x,a] ↔ z = x ∨ z ∈ [a]
        simp [lt]
      · have gt : a < x := lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm eq)
        simp only [insertKey,eq,lt,↓reduceIte]
        change [a,x].Pairwise (· < ·) ∧ ∀ z, z ∈ [a,x] ↔ z = x ∨ z ∈ [a]
        simp [gt,or_comm]
  | node cs deg =>
    have close := rootSite_closes hg cs deg x
    have sorted := atSite_correct hg (rootSite hg cs deg x) x (rootSite_surrounds hg cs deg x ord) (close ▸ ord)
    simpa only [insertKey,close] using sorted

/-- Run all historical endpoint insertions. Duplicate keys are searched
again but a second copy is never installed. The history includes exactly
the splits performed by this comparison-guided construction. -/
def runKeys {g} (hg : 2 ≤ g) : List ℝ → Root ℝ g × List (List ℕ)
  | [] => (.empty,[])
  | x::xs =>
    let (t,logs) := runKeys hg xs
    let step := insertKey hg x t
    (step.tree,step.splitHeights :: logs)

theorem runKeys_correct {g} (hg : 2 ≤ g) (xs : List ℝ) :
    let (t,logs) := runKeys hg xs
    History hg t logs ∧ t.keys.Pairwise (· < ·) ∧ ∀ x, x ∈ t.keys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨.empty,List.Pairwise.nil,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨hist,ord,mem⟩ := ih
    have step := insertKey_correct hg (runKeys hg xs).1 x ord
    exact ⟨.push hist (insertKey_step hg _ x),step.1,fun z => (step.2 z).trans (by rw [mem,List.mem_cons])⟩

end DCH.IntervalTree.BTree
