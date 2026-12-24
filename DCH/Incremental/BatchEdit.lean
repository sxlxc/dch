module

public import DCH.Incremental.Edit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Incremental
open RBTree RBNode Merger

def keys (t : Tree) := (t.toList.map key).toFinset

@[simp] theorem mem_keys {t : Tree} {x : ℝ} : x ∈ keys t ↔ ∃ v ∈ t, key v = x := by
  simp [keys]

theorem card_keys {t : Tree} (wf : t.WF order) : (keys t).card = t.size := by
  rw [keys,List.toFinset_card_of_nodup (keys_nodup wf),List.length_map,RBNode.size_eq]

theorem write_keys {t : Tree} (wf : t.WF order) (v : Neighbors) :
    keys (write t v).1 = insert (key v) (keys t) := by
  have spec := (write_spec wf v).2.1
  ext x; simp only [Finset.mem_insert,mem_keys,spec]
  grind

theorem removeMany_keys {t : Tree} (wf : t.WF order) (vs : List Neighbors) :
    keys (removeMany vs t).1 = keys t \ (vs.map key).toFinset := by
  have spec := (removeMany_spec vs t wf t.size le_rfl).2.1
  ext x; simp only [Finset.mem_sdiff,mem_keys,spec,List.mem_toFinset,List.mem_map]
  grind

def writeMany (xs : List Neighbors) (t : Tree) : Tree × ℕ :=
  match xs with
  | [] => (t,1)
  | v::vs =>
    let (u,n) := write t v
    let (w,m) := writeMany vs u
    (w,n+m+1)

theorem writeMany_spec (xs : List Neighbors) {t : Tree} (wf : t.WF order) (n : ℕ)
    (cap : t.size+xs.length ≤ n) :
    (writeMany xs t).1.WF order ∧
    keys (writeMany xs t).1 = (xs.map key).toFinset ∪ keys t ∧
    (∀ v ∈ (writeMany xs t).1, v ∈ xs ∨ v ∈ t ∧ ∀ x ∈ xs, key v ≠ key x) ∧
    (writeMany xs t).2 ≤ xs.length*(2*(n+1).log2+3)+1 := by
  induction xs generalizing t with
  | nil => exact ⟨wf,by simp [writeMany],by simp [writeMany],by simp [writeMany]⟩
  | cons v vs ih =>
    obtain ⟨wu,mem,cost⟩ := write_spec wf v
    have cap' : (write t v).1.size+vs.length ≤ n := by
      rw [← card_keys wu,write_keys wf]
      have bound := Finset.card_insert_le (key v) (keys t)
      rw [card_keys wf] at bound
      simp only [List.length_cons] at cap
      omega
    obtain ⟨w,ks,vals,time⟩ := ih wu cap'
    refine ⟨w,?_,?_,?_⟩
    · change keys (writeMany vs (write t v).1).1 = _
      rw [ks,write_keys wf]
      ext x; simp
    · intro x hx
      rcases vals x hx with h | ⟨old,diff⟩
      · exact .inl (.tail _ h)
      rcases (mem x).mp old with rfl | ⟨prev,neq⟩
      · exact .inl (.head _)
      · exact .inr ⟨prev,by simpa [neq] using diff⟩
    · have h := wf.depth_bound
      have le := (Nat.le_log2 (show n+1 ≠ 0 by omega)).mpr ((Nat.log2_self_le
        (show t.size+1 ≠ 0 by omega)).trans (show t.size+1 ≤ n+1 by omega))
      change (write t v).2+(writeMany vs (write t v).1).2+1 ≤ _
      rw [List.length_cons,Nat.succ_mul vs.length]
      omega

end DCH.Incremental
