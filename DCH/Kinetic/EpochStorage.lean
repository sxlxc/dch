module

public import DCH.Kinetic.EpochTrace

/-! Retained records of a completed epoch. Count primary block instances
including vacant slots, the secondary heap and its metadata, the four
slot trees, rank and free lists, and historical external handle records.
Route descriptors in this accounting are shared by references to a slot. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Tournament

def epochSlots {K H D j t} {A : Instance H D} (s : EpochState K H A j t) :=
  s.layer.ranks.flatten ++ s.layer.free

def handleList {K H D j t} {A : Instance H D} (s : EpochState K H A j t) :=
  (epochSlots s).flatMap s.directory.handles.get

theorem handleList_complete {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t)
    {n} (ok : s.OK P n) (i : Address) :
    i ∈ handleList s ↔ ∃ c, s.directory.cells i = some c := by
  rw [handleList,List.mem_flatMap]
  constructor
  · rintro ⟨r,_,hit⟩
    obtain ⟨c,read,_⟩ := (ok.2.2.refers i r).1 hit
    exact ⟨c,read⟩
  · rintro ⟨c,read⟩
    exact ⟨c.slot,ok.1.complete _,(ok.2.2.refers ..).2 ⟨_,read,rfl⟩⟩

theorem total_slot_weight {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t)
    {n} (ok : s.OK P n) : ((epochSlots s).map (fun i => P.weight (s.layer.blocks.get i))).sum = n := by
  have zero : ∀ i ∈ s.layer.free, P.weight (s.layer.blocks.get i) = 0 := by
    intro i hi
    rw [ok.1.unused i (fun h => (List.nodup_append.mp ok.1.distinct).2.2 i h i hi rfl),P.empty_weight]
  have freeSum := List.sum_eq_zero (l := s.layer.free.map (fun i => P.weight (s.layer.blocks.get i)))
    (fun _ h => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h; exact zero i hi)
  simpa only [epochSlots,List.map_append,List.sum_append,freeSum,add_zero,mass,flatten_rank,List.map_map,
    Function.comp_def] using ok.2.1.2

theorem handleList_size {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t)
    {n} (ok : s.OK P n) : (handleList s).length = n := by
  simpa only [handleList,List.length_flatMap,Function.comp_def,ok.2.2.sizes] using total_slot_weight P s ok

def epochStorage {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t) :=
  let l := s.layer
  let m := l.secondary.metadata
  let slots := epochSlots s
  (slots.map (fun r => P.space (l.blocks.get r))).sum +
    A.space l.secondary.heap.data + m.active.card + m.held.card +
    4*cells l.secondary.events + slots.length*(epochHeight j+2) + l.ranks.length +
    2*(handleList s).length + 1

theorem epoch_storage_bound {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t)
    {n} (ok : s.OK P n) (large : 256 ≤ j) :
    epochStorage P s ≤ 2000*(A.factor+P.factor+1)*(n+2^j+1) := by
  let l := s.layer
  let m := l.secondary.metadata
  let slots := epochSlots s
  let h := epochHeight j
  have count : slots.length = 2^h := by simpa [slots,epochSlots,h] using allocated_epoch P s.layer ok.1
  have ac : m.active.card ≤ 2^h := by
    have hc := entries_count l.secondary.records l.ranks.flatten
    rw [←show m.active = _ from ok.1.active] at hc
    have hs : l.ranks.flatten.length ≤ slots.length := by simp [slots,epochSlots,l]
    omega
  have activeH := m.density
  have held := m.inserted
  have secondary := A.space_bound l.secondary.heap.correct
  change A.space l.secondary.heap.data ≤ A.factor*(m.history+1) at secondary
  have cost (xs : List (Route h)) : (xs.map (fun r => P.space (l.blocks.get r))).sum ≤
      P.factor*((xs.map (fun r => P.weight (l.blocks.get r))).sum + xs.length) := by
    induction xs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith [P.space_ok (l.blocks.get r)]
  have prim := cost slots
  rw [show (slots.map (fun r => P.weight (l.blocks.get r))).sum = n from total_slot_weight P s ok,count] at prim
  have lev : l.ranks.length ≤ 1+n := by
    have deg : 2 ≤ degree j := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales large).1
    have ub := (Blocks.rank_bound deg n).1.trans (Nat.add_le_add_left (Nat.log_le_self _ _) 1)
    rw [←ok.2.1.1,List.length_map] at ub; exact ub
  have tree := cells_eq l.secondary.events
  have scale : 2^h*(h+1) ≤ 96*2^j := (epoch_storage large).2
  have one : 2^h ≤ 96*2^j := (Nat.le_mul_of_pos_right _ (Nat.succ_pos h)).trans scale
  have inner : m.history ≤ 2*(96*2^j) := by omega
  have ah := Nat.mul_le_mul_left A.factor (Nat.add_le_add_right inner 1)
  have ph := Nat.mul_le_mul_left P.factor (Nat.add_le_add_left one n)
  have outer := handleList_size P s ok
  change (slots.map (fun r => P.space (l.blocks.get r))).sum +
    A.space l.secondary.heap.data + m.active.card + m.held.card + 4*cells l.secondary.events +
    slots.length*(h+2) + l.ranks.length + 2*(handleList s).length + 1 ≤ _
  change cells l.secondary.events + 1 = 2*2^h at tree
  rw [count,outer]
  nlinarith

end DCH.Kinetic
