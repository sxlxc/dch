module

public import DCH.KLevel.Event
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import DCH.Machine

/-! Slope and intercept sorting at minus infinity gives the initial
partition without constructing any arrangement intersection. -/

@[expose] public section

noncomputable section

namespace DCH.KLevel

open Cslib.Algorithms.Lean

abbrev LeftKey := Lex (ℝ × ℝ)

def encode (p : Point) : LeftKey := toLex (-p.1,-p.2)
def decode (k : LeftKey) : Point := (-(ofLex k).1,-(ofLex k).2)

@[simp] theorem decode_encode (p : Point) : decode (encode p) = p := by simp [encode,decode]
@[simp] theorem encode_decode (k : LeftKey) : encode (decode k) = k := by simp [encode,decode]

theorem leftOrder_decode {a b : LeftKey} (h : a < b) : RightOrder none (decode a) (decode b) := by
  simpa [RightOrder,decode,eq_comm] using (Prod.Lex.lt_iff.mp h)

def sortedKeys (S : Finset Point) : TimeM ℕ (List LeftKey) := TimeM.mergeSort (S.toList.map encode)
def leftList (S : Finset Point) := (sortedKeys S).ret.map decode

theorem leftList_spec (S : Finset Point) : (leftList S).Perm S.toList ∧
    (leftList S).Pairwise (RightOrder none) ∧ (sortedKeys S).time ≤ S.card*Nat.clog 2 S.card := by
  obtain ⟨hs,hp⟩ := TimeM.mergeSort_correct (S.toList.map encode)
  have hnd := hp.nodup_iff.mpr (S.nodup_toList.map (Function.LeftInverse.injective decode_encode))
  have ht : (sortedKeys S).ret.Pairwise (· < ·) := (hs.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  refine ⟨?_,?_,?_⟩
  · simpa [leftList,sortedKeys,List.map_map,Function.comp_def] using hp.map decode
  · apply List.pairwise_map.mpr
    exact ht.imp (fun h => leftOrder_decode h)
  · simpa [sortedKeys] using TimeM.mergeSort_time (S.toList.map encode)

def initial (S : Finset Point) (rank : ℕ) (hr : rank < S.card) : Partition S rank := by
  let L := leftList S
  obtain ⟨perm,pair,_⟩ := leftList_spec S
  have hlen : L.length = S.card := by simpa [L] using perm.length_eq
  have hr' : rank < L.length := hlen ▸ hr
  let lo := L.take rank
  let hi := L.drop (rank+1)
  let mid := L[rank]
  have shape : lo ++ mid :: hi = L := by rw [←List.drop_eq_getElem_cons hr']; exact List.take_append_drop _ _
  have hsort : (lo++mid::hi).Pairwise (RightOrder none) := shape ▸ pair
  have hn : (lo++mid::hi).Nodup := shape ▸ perm.nodup_iff.mpr S.nodup_toList
  obtain ⟨_,hhi,hcross⟩ := List.pairwise_append.mp hsort
  refine ⟨lo.toFinset,mid,hi.toFinset,none,?_,?_,?_,?_,?_⟩
  · intro p
    have hmem : p ∈ S ↔ p ∈ lo++mid::hi := by rw [shape]; simpa using perm.mem_iff.symm
    simpa only [List.mem_append,List.mem_cons,List.mem_toFinset] using hmem
  · apply Finset.disjoint_left.mpr
    intro p hp hm
    exact hn.disjoint (List.mem_toFinset.mp hp) (List.mem_cons_of_mem _ (List.mem_toFinset.mp hm))
  · rw [List.toFinset_card_of_nodup (List.nodup_append.mp hn).1]
    simp [lo,min_eq_left hr'.le]
  · intro a ha; exact hcross a (List.mem_toFinset.mp ha) _ (by simp)
  · intro a ha; exact (List.pairwise_cons.mp hhi).1 a (List.mem_toFinset.mp ha)

@[simp] theorem initial_start (S : Finset Point) (rank : ℕ) (hr : rank < S.card) :
    (initial S rank hr).start = none := by simp [initial]

end DCH.KLevel
