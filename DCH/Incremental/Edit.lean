module

public import DCH.Incremental.Search
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Editing vertex records by abscissa. A replacement at an existing key
installs new incident links. No record comparison reads the hidden set. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open Merger RBTree RBNode

def write (t : Tree) (v : Neighbors) := Columns.Tree.insert order v t

theorem write_spec {t : Tree} (wf : t.WF order) (v : Neighbors) :
    (write t v).1.WF order ∧ (∀ q, q ∈ (write t v).1 ↔ q = v ∨ q ∈ t ∧ key q ≠ key v) ∧
    (write t v).2 ≤ t.depth+2 := by
  obtain ⟨eq,cost⟩ := Columns.Tree.insert_spec order v t
  refine ⟨eq ▸ wf.insert,?_,cost⟩
  intro q
  obtain ⟨_,_,hb⟩ := wf.out.2
  change q ∈ (Columns.Tree.insert order v t).1 ↔ _
  rw [eq,mem_insert hb wf.out.1]
  have find : t.find? (order v) = some q ↔ q ∈ t ∧ order v q = .eq := wf.out.1.find?_some
  have iff : order v q = .eq ↔ key v = key q := compare_eq_iff_eq
  grind

def remove (t : Tree) (v : Neighbors) := Columns.Tree.erase (order v) t

private theorem erase_member {t : Tree} (ord : t.Ordered order) (v q : Neighbors) :
    q ∈ t.erase (order v) ↔ q ∈ t ∧ key q ≠ key v := by
  rw [← RBNode.mem_toList,RBNode.erase,RBNode.setBlack_toList]
  induction t with
  | nil => simp [RBNode.del]
  | node c l a r il ir =>
    obtain ⟨left,right,lo,ro⟩ := (RBNode.Ordered.eq_2 .. ▸ ord)
    have hleft (hm : q ∈ l) : key q < key a := compare_lt_iff_lt.mp ((All_def.mp left) q hm).1
    have hright (hm : q ∈ r) : key a < key q := compare_lt_iff_lt.mp ((All_def.mp right) q hm).1
    specialize il lo
    specialize ir ro
    cases e : order v a with
    | eq =>
      have hk : key v = key a := compare_eq_iff_eq.mp e
      simp only [RBNode.del,e]
      rw [Columns.Tree.mem_append_tree]
      simp only [RBNode.mem_toList,mem_node]
      grind
    | lt =>
      have hk : key v < key a := compare_lt_iff_lt.mp e
      cases h : l.isBlack <;> simp only [RBNode.del,e,h,balLeft_toList,toList_node,
        List.mem_append,List.mem_cons,il,RBNode.mem_toList,mem_node] <;> grind
    | gt =>
      have hk : key a < key v := compare_gt_iff_gt.mp e
      cases h : r.isBlack <;> simp only [RBNode.del,e,h,balRight_toList,toList_node,
        List.mem_append,List.mem_cons,ir,RBNode.mem_toList,mem_node] <;> grind

theorem remove_spec {t : Tree} (wf : t.WF order) (v : Neighbors) :
    (remove t v).1.WF order ∧ (∀ q, q ∈ (remove t v).1 ↔ q ∈ t ∧ key q ≠ key v) ∧
    (remove t v).2 ≤ 2*t.depth+2 := by
  obtain ⟨eq,cost⟩ := Columns.Tree.erase_spec (order v) t
  change (Columns.Tree.erase (order v) t).1.WF order ∧ _ ∧ _
  exact ⟨eq ▸ wf.erase,fun q => eq ▸ erase_member wf.out.1 v q,cost⟩

theorem keys_nodup {t : Tree} (wf : t.WF order) : (t.toList.map key).Nodup :=
  List.pairwise_map.mpr (wf.out.1.toList_sorted.imp (fun h => (compare_lt_iff_lt.mp h.1).ne))

theorem size_le_of_sub {t u : Tree} (wf : t.WF order) (wu : u.WF order) (sub : ∀ q ∈ u, q ∈ t) :
    u.size ≤ t.size := by
  have subset : (u.toList.map key).toFinset ⊆ (t.toList.map key).toFinset := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := key) (mem_toList.mpr (sub _ (mem_toList.mp hq))))
  simpa only [RBNode.size_eq,List.toFinset_card_of_nodup (keys_nodup wf),
    List.toFinset_card_of_nodup (keys_nodup wu),List.length_map] using Finset.card_le_card subset

def removeMany : List Neighbors → Tree → Tree × ℕ
  | [],t => (t,1)
  | v::vs,t =>
    let (t',i) := remove t v
    let (u,j) := removeMany vs t'
    (u,i+j+1)

theorem removeMany_spec (vs : List Neighbors) (t : Tree) (wf : t.WF order) (n : ℕ) (cap : t.size ≤ n) :
    (removeMany vs t).1.WF order ∧
    (∀ q, q ∈ (removeMany vs t).1 ↔ q ∈ t ∧ ∀ v ∈ vs, key q ≠ key v) ∧
    (removeMany vs t).2 ≤ vs.length*(4*(n+1).log2+3)+1 := by
  induction vs generalizing t with
  | nil => exact ⟨wf,by simp [removeMany],by simp [removeMany]⟩
  | cons v vs ih =>
    obtain ⟨wu,mem,cost⟩ := remove_spec wf v
    have smaller := size_le_of_sub wf wu (fun q h => ((mem q).mp h).1)
    obtain ⟨wt,rest,time⟩ := ih _ wu (smaller.trans cap)
    have hd := wf.depth_bound
    have le := (Nat.le_log2 (show n+1≠0 by omega)).mpr ((Nat.log2_self_le
      (show t.size+1 ≠ 0 by omega)).trans (Nat.succ_le_succ cap))
    refine ⟨wt,?_,?_⟩
    · intro q
      change q ∈ (removeMany vs (remove t v).1).1 ↔ _
      rw [rest,mem]
      simp only [List.forall_mem_cons]
      tauto
    · simp only [removeMany,List.length_cons]
      rw [Nat.succ_mul vs.length]
      omega

end DCH.Incremental
