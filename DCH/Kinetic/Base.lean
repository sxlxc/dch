module

public import DCH.Kinetic.BaseQuery

/-! Convert the insertion-only upper chain into the base kinetic heap of
Theorem 6, including the first unrestricted query time and deletion that
reconstructs the chain from the surviving actual inputs. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild

theorem BaseStore.erase_ok {K} (I : Incremental K) {s S t n} (ok : BaseStore.Rep I s S t n)
    (p : Point) (member : p ∈ S) :
    let z := s.erase I p
    z.ret.Rep I (S.erase p) t n ∧
      z.time + z.ret.credit I ≤ s.credit I + (24*(I.factor+1))*(n*logBudget n+1) := by
  obtain ⟨set,clock,nd,cap,rep,_⟩ := ok
  let kept := s.inputs.erase p
  have set' : kept.toFinset = S.erase p := by
    ext q; simp only [kept,List.mem_toFinset,nd.mem_erase_iff,Finset.mem_erase,←set,BaseStore.contents]
  have keptND : kept.Nodup := nd.erase p
  have size : kept.length = (S.erase p).card := by rw [←set',List.toFinset_card_of_nodup keptND]
  have small := Finset.card_erase_add_one member
  have keepN : kept.length ≤ n := by omega
  obtain ⟨valid,work⟩ := I.load_ok kept I.empty_rep keptND (by simp) (N := n) (by simpa using keepN)
  rw [Finset.empty_union,set'] at valid work
  rw [I.empty_credit,Nat.zero_add] at work
  obtain ⟨cache,seek⟩ := I.seekAt_ok valid s.time
  have next : (s.erase I p).ret.contents = S.erase p := set'
  refine ⟨⟨next,clock,keptND,by omega,valid,clock ▸ cache⟩,?_⟩
  have used := I.space_bound rep
  have cnt : s.inputs.length = S.card := by rw [←set,BaseStore.contents,List.toFinset_card_of_nodup nd]
  have lg := logBudget_mono (show (S.erase p).card ≤ n by omega)
  have pos : 1 ≤ logBudget n := Nat.le_add_right 1 _
  have np : 1 ≤ n := by omega
  have charge := searchBank_cap _ _ (units_bound (S.erase p) s.time)
  have upper := Nat.mul_le_mul (show (S.erase p).card+1 ≤ n by omega) (Nat.add_le_add_right lg 1)
  have bank := Nat.mul_le_mul_left I.factor (charge.trans upper)
  have workBound := Nat.mul_le_mul_right (I.factor*logBudget n+1) keepN
  have seekBound := Nat.mul_le_mul_left I.factor lg
  have unit := Nat.mul_le_mul_left I.factor (Nat.le_mul_of_pos_left (logBudget n) np)
  have unit' := Nat.mul_le_mul_left I.factor (Nat.le_mul_of_pos_right n pos)
  have oldBound := Nat.mul_le_mul_left I.factor (Nat.add_le_add_right cap 1)
  have costN := Nat.le_mul_of_pos_right n pos
  change s.inputs.length + I.space s.chain + (I.load I.empty kept).time +
    (I.seekAt (I.load I.empty kept).ret s.time).time + 2 + _ ≤ _
  unfold BaseStore.credit
  rw [next,cnt]
  change S.card + I.space s.chain + (I.load I.empty kept).time +
    (I.seekAt (I.load I.empty kept).ret s.time).time + 2 +
    (I.potential (I.load I.empty kept).ret (S.erase p) +
      I.factor*searchBank (S.erase p).card (baseUnits (S.erase p) s.time)) ≤ _
  nlinarith

def BaseStore.empty {K} (I : Incremental K) (t : Option ℝ) : BaseStore K := ⟨I.empty,[],t,none⟩

theorem BaseStore.empty_valid {K} (I : Incremental K) (t : Option ℝ) :
    (empty I t).Rep I ∅ t 0 ∧ (empty I t).credit I = 0 := by
  have noCache : cacheOK ∅ none t := by
    cases t with
    | none => rfl
    | some u => exact ⟨by simp,by simp⟩
  have noUnits : baseUnits ∅ t = 0 := by cases t <;> simp [baseUnits,futureLines]
  exact ⟨⟨rfl,rfl,List.nodup_nil,by simp,I.empty_rep,noCache⟩,
    by simp [empty,credit,contents,I.empty_credit,noUnits,searchBank]⟩

/-- Base deletion takes O(n log n), insertion takes amortized O(log n),
and a kinetic minimum takes amortized O(1). All three use the same stored
state and potential and meet the insertion-history interface of Lemma 7. -/
def Incremental.baseHeap {K} (I : Incremental K) : Instance (BaseStore K) (fun n => n*logBudget n) where
  rep := BaseStore.Rep I
  empty := BaseStore.empty I
  insert := BaseStore.add I
  delete := BaseStore.erase I
  query := BaseStore.query I
  potential := BaseStore.credit I
  space s := I.space s.chain + s.inputs.length + 3
  factor := 24*(I.factor+1)
  empty_rep t := (BaseStore.empty_valid I t).1
  empty_credit t := (BaseStore.empty_valid I t).2
  space_bound := by
    rintro s S t n ⟨set,_,nd,cap,rep,_⟩
    have len : s.inputs.length = S.card := by rw [←set,BaseStore.contents,List.toFinset_card_of_nodup nd]
    have bound := I.space_bound rep
    have maxSize := Nat.mul_le_mul_left I.factor (Nat.add_le_add_right cap 1)
    rw [len]; nlinarith
  insert_ok := BaseStore.add_ok I
  delete_ok := BaseStore.erase_ok I
  query_ok := BaseStore.query_ok I

end DCH.Kinetic
