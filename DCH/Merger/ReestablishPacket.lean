module

public import DCH.Merger.OpenPhaseTwo
import Mathlib.Tactic

/-! The second phase needs only the absolute rank interval of the
edited packet. Even when working guards are far from the splice, the
closed endpoints of a reversed band lie between its two true neighbors. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

namespace Overlay.ColumnArray

/-- Reset both cursors using stored absolute ranks, retaining the
underlying key and point arrays even when the previous view is empty. -/
def window {L : List Point} (back : ColumnArray L) (first past : ℕ) (le : first≤past) (bound : past≤L.length) : ColumnArray L where
  keys := {back.keys with first:=first, past:=past, ordered:=le, bounded:=by simpa [back.keys_eq] using bound}
  points := back.points
  points_eq := back.points_eq
  keys_eq := back.keys_eq

theorem window_valid {L P M Q : List Point} (back : ColumnArray L) (shape : L=P++M++Q) (x : ℝ)
    (left : ∀ z∈P, z.1≤x) (right : ∀ z∈Q, x<z.1) :
    (back.window P.length (P.length+M.length) (by omega) (by simp [shape])).Valid x := by
  subst L
  constructor
  · intro i hi prev
    change i<P.length at prev
    rw [List.getElem_append_left (by simp; omega),List.getElem_append_left prev]
    exact left _ (List.getElem_mem ..)
  · intro i hi next
    change P.length+M.length ≤ i at next
    rw [List.getElem_append_right (by simpa using next)]
    exact right _ (List.getElem_mem ..)

end Overlay.ColumnArray
namespace SpliceView
variable {V T : Finset Point} {v : SpliceView}

/-- A constant-size header for the updated chain backed by its existing
arrays. The two ranks are those of the retained splice boundaries. -/
def Valid.packetArray (edit : v.Valid V T) (back : ColumnArray (UpperChain T)) : ColumnArray (UpperChain T) :=
  back.window v.prefixPart.length (v.prefixPart.length+v.patch.length) (by omega) (by simp [edit.new_patch])

theorem Valid.packetArray_cost (edit : v.Valid V T) (back : ColumnArray (UpperChain T)) :
    SplitArray.potential (edit.packetArray back).keys.size≤3*(v.fresh.length+2) := by
  have size : (edit.packetArray back).keys.size=v.patch.length := by simp [packetArray,ColumnArray.window,SplitArraySpec.size]
  rw [size,SplitArray.potential]
  have small := v.patch_length
  omega

theorem Valid.packetArray_valid (edit : v.Valid V T) (back : ColumnArray (UpperChain T))
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r) {x : ℝ} (range : x∈Icc l.1 r.1) :
    (edit.packetArray back).Valid x := by
  unfold packetArray
  apply ColumnArray.window_valid back edit.new_patch
  · intro z m
    have sorted := upperChain_increasing T
    rw [edit.new_patch] at sorted
    have le := (List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 z m l (by simp [patch,left])
    exact le.le.trans range.1
  · intro z m
    have sorted := upperChain_increasing T
    rw [edit.new_patch] at sorted
    have lt := (List.pairwise_append.mp sorted).2.2 r (List.mem_append_right _ (by simp [patch,right])) z m
    exact range.2.trans_lt lt

end SpliceView
namespace Historical
variable {S V T : Finset Point} {G : Finset Shortcut}
local notation "U" => discretize T G
local notation "Prior" => discretize V G

theorem reverse_endpoints {a b : ℝ} {F : List (SiteBand S T G)} (tiles : SiteBand.Tiling U a b F)
    {v : SpliceView} (edit : v.Valid V T) (wings : Wings v S V G a b)
    (oldSpan : ∀ x∈Icc a b, Spans (UpperChain Prior) x)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {i j : ReverseEnd S T G} (mem : SiteBand.reversed i j∈F) :
    l.1 ≤ i.column ∧ j.column≤r.1 := by
  have inside (x : ℝ) (h : x∈Ioo i.column j.column) := confined tiles edit wings oldSpan _ mem x h
  have lt : i.column<j.column := (tiles.restrictions _ mem).2.2.1
  constructor
  · by_contra! h
    obtain ⟨x,lo,hi⟩ := exists_between (lt_min lt h)
    exact inside x ⟨lo,hi.trans_le (min_le_left ..)⟩ (.inl ⟨l,left,hi.trans_le (min_le_right ..)⟩)
  · by_contra! h
    obtain ⟨x,lo,hi⟩ := exists_between (max_lt lt h)
    exact inside x ⟨(le_max_left ..).trans_lt lo,hi⟩ (.inr ⟨r,right,(le_max_right ..).trans_lt lo⟩)

end Historical
end DCH.Merger
