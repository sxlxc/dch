module

public import DCH.Incremental.Insert
public import DCH.Incremental.Seek
public import DCH.Kinetic.Base
import Mathlib.Tactic

/-! A deleted chain vertex pays for its red-black deletion. The logarithmic
budget increases with the number of inputs, including hidden points. The
prefix-sum bank shifts past the live input count to pay at its current rate. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open RBTree RBNode Merger Rebuild Kinetic Cslib.Algorithms.Lean

private theorem log_le (n m : ℕ) (le : n ≤ m) : (n+1).log2 ≤ logBudget m := by
  have h := Nat.log_le_clog 2 (n+1)
  rw [← Nat.log2_eq_log_two] at h
  exact (h.trans (Nat.le_add_left _ 1)).trans (logBudget_mono le)

private theorem bracket_cost (T : Tree) (p : Point) : (bracket T p).2 ≤ 2*T.depth+3 := by
  have l := boundary_cost true (fun v => decide (key v ≤ p.1)) T
  have r := boundary_cost false (fun v => decide (p.1 ≤ key v)) T
  dsimp only [bracket]; omega

private theorem patch_len (l r : Option Neighbors) (p : Point) : (patches p l r).length ≤ 3 := by
  cases l <;> cases r <;> simp [patches]

theorem publish_account {T S p} (rep : Rep T S) (fresh : p ∉ S) :
    let k := (obsolete p T).1.length
    k ≤ T.size ∧ (publish T p).1.size+k ≤ T.size+3 ∧
      (publish T p).2 ≤ 80*(k+1)*logBudget S.card := by
  classical
  let dead := (obsolete p T).1
  let xs := patches p (endRecord true T p) (endRecord false T p)
  let u := (removeMany dead T).1
  have wu := (removeMany_spec dead T rep.wf S.card rep.size_le)
  have count := patch_len (endRecord true T p) (endRecord false T p) p
  change xs.length ≤ 3 at count
  have sub : dead.Sublist T.toList := by dsimp only [dead]; rw [obsolete_spec rep fresh]; exact List.filter_sublist ..
  have nd := (keys_nodup rep.wf).sublist (sub.map key)
  have contained : (dead.map key).toFinset ⊆ keys T := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact mem_keys.mpr ⟨v,mem_toList.mp (sub.subset hv),rfl⟩
  have paid := Finset.card_sdiff_add_card_eq_card contained
  rw [← removeMany_keys rep.wf dead,card_keys wu.1,List.toFinset_card_of_nodup nd,List.length_map,
    card_keys rep.wf] at paid
  change u.size+dead.length = T.size at paid
  have pop := rep.size_le
  have result := writeMany_spec xs wu.1 (S.card+3) (by change u.size+xs.length ≤ _; omega)
  have finalSize := Finset.card_union_le (xs.map key).toFinset (keys u)
  rw [←result.2.1,card_keys result.1,card_keys wu.1] at finalSize
  change (writeMany xs u).1.size ≤ (xs.map key).toFinset.card+u.size at finalSize
  have len := List.toFinset_card_le (l := xs.map key)
  rw [List.length_map] at len
  have height := rep.depth_le
  have lg := log_le S.card S.card le_rfl
  have extended := log_le (S.card+3) (S.card+3) le_rfl
  have twice := logBudget_twice (n := S.card+1) (m := S.card+3) (by omega)
  have once := logBudget_twice (n := S.card) (m := S.card+1) (by omega)
  have left := boundary_cost true (keep true p) T
  have right := boundary_cost false (keep false p) T
  have scan := obsolete_cost p T
  change (obsolete p T).2 ≤ (dead.length+1)*(2*T.depth+1) at scan
  have edit := wu.2.2
  have install := result.2.2.2
  change (writeMany xs u).2 ≤ xs.length*(2*(S.card+3+1).log2+3)+1 at install
  have m₁ := Nat.mul_le_mul_left (dead.length+1)
    (show 2*T.depth+1 ≤ 4*logBudget S.card+1 by omega)
  have m₂ := Nat.mul_le_mul_left dead.length (show 4*(S.card+1).log2+3 ≤ 4*logBudget S.card+3 by omega)
  have m₃ := Nat.mul_le_mul count (show 2*(S.card+3+1).log2+3 ≤ 2*logBudget S.card+7 by omega)
  have pos : 1 ≤ logBudget S.card := Nat.le_add_right 1 _
  have one := Nat.mul_le_mul_left dead.length pos
  change dead.length ≤ T.size ∧ (writeMany xs u).1.size+dead.length ≤ T.size+3 ∧
    (boundary true (keep true p) T).2+(boundary false (keep false p) T).2+
    (obsolete p T).2+(removeMany dead T).2+(writeMany xs u).2+4 ≤ 80*(dead.length+1)*logBudget S.card
  refine ⟨by omega,by omega,?_⟩
  nlinarith only [pos,one,left,right,height,lg,scan,edit,install,m₁,m₂,m₃]

def credit (T : Tree) (S : Finset Point) := 80*searchBank S.card T.size

theorem bank_edit {n v w k : ℕ} (fit : v ≤ n) (paid : k ≤ v) (next : w+k ≤ v+3) :
    k*logBudget n+searchBank (n+1) w ≤ searchBank n v + 12*logBudget (n+1) := by
  let r := v-k
  have partition : r+k=v := Nat.sub_add_cancel paid
  have prev := bank_saved (n+r) k
  have mono := Nat.mul_le_mul_left k (logBudget_mono (show n ≤ n+r by omega))
  have rb := bank_mono (show n ≤ n+r by omega)
  have spent : k*logBudget n+searchBank n r ≤ searchBank n v := by
    unfold searchBank; rw [Nat.add_assoc,partition] at prev; omega
  have add := searchBank_insert n (r+1) w (by omega) (by omega)
  have double := logBudget_twice (n := n) (m := n+r+1) (by omega)
  have inc : logBudget n ≤ logBudget (n+1) := logBudget_mono (Nat.le_succ n)
  have pos : 1 ≤ logBudget (n+1) := Nat.le_add_right 1 _
  have one : searchBank n (r+1) ≤ searchBank n r + (logBudget n+1) := by
    unfold searchBank; rw [← Nat.add_assoc,bank]; omega
  omega

theorem addPoint_cost {T S} (rep : Rep T S) {p : Point} (fresh : p ∉ S) :
    (addPoint T p).2 + credit (addPoint T p).1 (insert p S) ≤ credit T S + 1100*logBudget (S.card+1) := by
  have size := rep.size_le
  have height := rep.depth_le
  have lg := log_le S.card S.card le_rfl
  have search := bracket_cost T p
  have inc : logBudget S.card ≤ logBudget (S.card+1) := logBudget_mono (Nat.le_succ S.card)
  have pos : 1 ≤ logBudget (S.card+1) := Nat.le_add_right 1 _
  simp only [addPoint,credit,Finset.card_insert_of_notMem fresh]
  split
  · obtain ⟨paid,delta,spent⟩ := publish_account rep fresh (p := p)
    have cost := bank_edit size paid delta
    nlinarith
  · change (bracket T p).2+1+80*searchBank (S.card+1) T.size ≤ _
    have reserve := searchBank_insert S.card T.size T.size (by omega) (by omega)
    omega

/-- The insertion-only base of the bootstrap, with bounded-size red-black
records and exact right-active searches. -/
def upperChain : Kinetic.Incremental Tree where
  rep := Rep
  empty := .nil
  insert T p := ⟨(addPoint T p).1,(addPoint T p).2⟩
  seek := seek
  potential := credit
  space T := T.size
  factor := 1100
  empty_rep := ⟨.mk trivial .nil,by simp,by simp [upperVertices]⟩
  empty_credit := by simp [credit,searchBank]
  space_bound := fun rep => by have := rep.size_le; omega
  insert_ok := fun rep _ fresh => ⟨addPoint_correct rep fresh,addPoint_cost rep fresh⟩
  seek_ok := by
    intro T S rep t
    obtain ⟨correct,bound⟩ := seek_correct rep t
    have pos : 1 ≤ logBudget S.card := Nat.le_add_right 1 _
    exact ⟨correct,by omega⟩

end DCH.Incremental
