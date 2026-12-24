module

public import DCH.Geometry.Columns
public import DCH.Columns.Tree
public import Mathlib.Order.Prod.Lex.Basic
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! A single lexicographically ordered tree stores all input points. Both
ends of a vertical column are found by following one path each. -/

@[expose] public section
noncomputable section
namespace DCH.Columns.Dictionary
open RBTree RBNode

abbrev Key := ℝ ×ₗ ℝ
abbrev Store := RBNode Key

private theorem erase_mem {t : Store} (ord : t.Ordered compare) (k p : Key) :
    p ∈ t.erase (compare k) ↔ p ∈ t ∧ p ≠ k := by
  rw [← RBNode.mem_toList,RBNode.erase,RBNode.setBlack_toList]
  induction t with
  | nil => simp [RBNode.del]
  | node c l a r il ir =>
    obtain ⟨left,right,lo,ro⟩ := (RBNode.Ordered.eq_2 .. ▸ ord)
    have hleft (hm : p ∈ l) : p < a := compare_lt_iff_lt.mp ((All_def.mp left) p hm).1
    have hright (hm : p ∈ r) : a < p := compare_lt_iff_lt.mp ((All_def.mp right) p hm).1
    specialize il lo
    specialize ir ro
    cases e : compare k a with
    | eq =>
      have hk : k = a := compare_eq_iff_eq.mp e
      simp only [RBNode.del,e]
      rw [Tree.mem_append_tree]
      simp only [RBNode.mem_toList,mem_node]
      grind
    | lt =>
      have hk := compare_lt_iff_lt.mp e
      cases h : l.isBlack <;> simp only [RBNode.del,e,h,balLeft_toList,toList_node,
        List.mem_append,List.mem_cons,il,RBNode.mem_toList,mem_node] <;> grind
    | gt =>
      have hk := compare_gt_iff_gt.mp e
      cases h : r.isBlack <;> simp only [RBNode.del,e,h,balRight_toList,toList_node,
        List.mem_append,List.mem_cons,ir,RBNode.mem_toList,mem_node] <;> grind

def contents (t : Store) : Finset Point := t.toList.toFinset.image ofLex

@[simp] theorem mem_contents {p : Point} {t : Store} : p ∈ contents t ↔ toLex p ∈ t := by
  simp [contents]

theorem size_eq_card (t : Store) (wf : t.WF compare) : t.size = (contents t).card := by
  have nd : t.toList.Nodup := wf.out.1.toList_sorted.imp
    (fun {a b} h => (compare_lt_iff_lt.mp h.1).ne)
  rw [RBNode.size_eq,contents,Finset.card_image_of_injective _ ofLex.injective,
    List.toFinset_card_of_nodup nd]

theorem insert_correct (t : Store) (wf : t.WF compare) (p : Point) :
    let (u,n) := Tree.insert compare (toLex p) t
    u.WF compare ∧ contents u = insert p (contents t) ∧
      n ≤ 2*((contents t).card+1).log2+2 := by
  have ⟨eq,hc⟩ := Tree.insert_spec compare (toLex p) t
  have hd := wf.depth_bound
  rw [size_eq_card t wf] at hd
  change (Tree.insert compare (toLex p) t).1.WF compare ∧ contents (Tree.insert compare (toLex p) t).1 = _ ∧ (Tree.insert compare (toLex p) t).2 ≤ _
  refine ⟨eq ▸ wf.insert,?_,by omega⟩
  ext q
  rw [eq,mem_contents,Finset.mem_insert,mem_contents]
  obtain ⟨_,_,bal⟩ := wf.out.2
  rw [mem_insert bal wf.out.1]
  have same (h : t.find? (compare (toLex p)) = some (toLex q)) : p = q :=
    toLex.injective (compare_eq_iff_eq.mp (find?_some_eq_eq (Option.mem_def.mpr h)))
  simp only [EmbeddingLike.apply_eq_iff_eq]
  grind

theorem erase_correct (t : Store) (wf : t.WF compare) (p : Point) :
    let (u,n) := Tree.erase (compare (toLex p)) t
    u.WF compare ∧ contents u = (contents t).erase p ∧
      n ≤ 4*((contents t).card+1).log2+2 := by
  have ⟨eq,hc⟩ := Tree.erase_spec (compare (toLex p)) t
  have hd := wf.depth_bound
  rw [size_eq_card t wf] at hd
  change (Tree.erase (compare (toLex p)) t).1.WF compare ∧ contents (Tree.erase (compare (toLex p)) t).1 = _ ∧ (Tree.erase (compare (toLex p)) t).2 ≤ _
  refine ⟨eq ▸ wf.erase,?_,by omega⟩
  ext q
  simp [eq,erase_mem wf.out.1,and_comm]

/-- On equality keep the current point as a fallback and look for a
strictly higher (respectively lower) point of the same column. -/
def endpoint (high : Bool) (x : ℝ) : Store → Option Key × ℕ
  | .nil => (none,1)
  | .node _ l k r =>
    if x < (ofLex k).1 then
      let (p,n) := endpoint high x l
      (p,n+1)
    else if (ofLex k).1 < x then
      let (p,n) := endpoint high x r
      (p,n+1)
    else
      let (p,n) := if high then endpoint high x r else endpoint high x l
      (p.or (some k),n+1)

theorem endpoint_cost (high : Bool) (x : ℝ) (t : Store) :
    (endpoint high x t).2 ≤ t.depth+1 := by
  induction t with
  | nil => exact le_rfl
  | node c l k r il ir =>
    simp only [endpoint,depth]
    split <;> (try split) <;> (try cases high) <;> simp <;> omega

def EndpointSpec (high : Bool) (x : ℝ) (t : Store) (answer : Option Key) : Prop :=
  (∀ p ∈ answer, p ∈ t ∧ (ofLex p).1 = x) ∧
  ∀ q ∈ t, (ofLex q).1 = x → ∃ p ∈ answer, if high then q ≤ p else p ≤ q

theorem endpoint_correct (high : Bool) (x : ℝ) (t : Store) (ord : t.Ordered compare) :
    EndpointSpec high x t (endpoint high x t).1 := by
  induction t with
  | nil => simp [EndpointSpec,endpoint]
  | node c l k r il ir =>
    obtain ⟨left,right,lo,ro⟩ := (RBNode.Ordered.eq_2 .. ▸ ord)
    obtain ⟨fl,gl⟩ := il lo
    obtain ⟨fr,gr⟩ := ir ro
    have leftOrd (q) (hm : q ∈ l) : q < k := compare_lt_iff_lt.mp ((All_def.mp left) q hm).1
    have rightOrd (q) (hm : q ∈ r) : k < q := compare_lt_iff_lt.mp ((All_def.mp right) q hm).1
    have xle {p q : Key} (h : p < q) : (ofLex p).1 ≤ (ofLex q).1 :=
      (Prod.Lex.lt_iff.mp h).elim le_of_lt (fun e => e.1.le)
    simp only [endpoint,EndpointSpec,mem_node]
    split
    · grind
    split
    · grind
    have hx : (ofLex k).1 = x := by linarith
    cases high
    · cases h : (endpoint false x l).1 <;> simp_all only [Bool.false_eq_true, reduceIte, Option.or, Option.mem_def, Option.some.injEq] <;> grind
    · cases h : (endpoint true x r).1 <;> simp_all only [reduceIte, Option.or, Option.mem_def, Option.some.injEq] <;> grind

end DCH.Columns.Dictionary
