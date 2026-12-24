module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowPair
import Mathlib.Tactic

/-! The asymmetric guard tests exactly partition the stitched chain into the prefix, phase-I window and suffix. Only the latter's first point and the prefix's last point are inspected. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

theorem filter_partition {a m b : List Point} {lo hi : ℝ} (order : lo≤hi)
    (left : ∀p∈a,p.1≤lo) (center : ∀p∈m,lo<p.1 ∧ p.1≤hi) (right : ∀p∈b,hi<p.1) :
    (a++m++b).filter (fun p => decide (p.1≤lo))=a ∧ (a++m++b).filter (fun p => decide (hi<p.1))=b := by
  simp only [List.filter_append]
  constructor
  · rw [List.filter_eq_self.mpr (fun p hp => decide_eq_true (left p hp)),
      List.filter_eq_nil_iff.mpr (fun p hp => by simp [(center p hp).1.not_ge]),
      List.filter_eq_nil_iff.mpr (fun p hp => by simp [(order.trans_lt (right p hp)).not_ge])]
    simp
  rw [List.filter_eq_nil_iff.mpr (fun p hp => by simp [((left p hp).trans order).not_gt]),
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [(center p hp).2.not_gt]),
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (right p hp))]
  simp

theorem unique_slice {a m b : List Point} {lo hi x : ℝ} {L : List Point}
    (at_ : x∈Set.Icc lo hi) (sort : L.Pairwise (fun p q => p.1<q.1)) (repr : L=a++m++b)
    (left : ∀p∈a,p.1≤lo) (center : ∀p∈m,lo<p.1 ∧ p.1≤hi) (right : ∀p∈b,hi<p.1)
    (cursor : Reestablish.Cursor L x) :
    let box := cursor.collect lo hi
    box.previous=a.getLast? ∧ box.middle=m ∧ box.following=b.head? := by
  obtain ⟨u,v,split,l,r,um,vm,mid,_⟩ := cursor.collect_spec at_ sort
  have eq := filter_partition (at_.1.trans at_.2) um mid vm
  rw [←split,repr] at eq
  have check := filter_partition (at_.1.trans at_.2) left center right
  have ua := eq.1.symm.trans check.1
  have vb := eq.2.symm.trans check.2
  rw [ua,vb] at split
  exact ⟨ua ▸ l,(List.append_cancel_left (List.append_cancel_right (repr.symm.trans split))).symm,vb ▸ r⟩

def middle (l r : MarkerGap.Prefix Point) (c : List Point) := l.taken.reverse++c++r.taken

theorem stitch_slice {a c b : List Point} {lo hi x : ℝ} {L : List Point}
    (at_ : x∈Set.Icc lo hi) (sort : L.Pairwise (fun p q => p.1<q.1)) (repr : L=a.reverse++c++b)
    (left : ∀p∈a,p.1≤hi) (center : ∀p∈c,lo<p.1 ∧ p.1≤hi) (right : ∀p∈b,lo<p.1)
    (cursor : Reestablish.Cursor L x) :
    let box := cursor.collect lo hi
    let l := lower lo a
    let r := upper hi b
    box.previous=l.rest.head? ∧ box.middle=middle l r c ∧ box.following=r.rest.head? ∧
      l.visits+r.visits≤box.middle.length+2 := by
  let l := lower lo a
  let r := upper hi b
  have cut : L=l.rest.reverse++middle l r c++r.rest := by
    have low : l.taken++l.rest=a := readWhile_append ..
    have high : r.taken++r.rest=b := readWhile_append ..
    rw [repr,←low,←high]
    simp only [middle,List.reverse_append,List.append_assoc]
  have asc := sort
  rw [repr] at asc
  have low := MarkerGap.readWhile_spec (accept false lo) a
    (List.pairwise_reverse.mp (List.pairwise_append.mp (List.pairwise_append.mp asc).1).1)
    (fun _ _ lt m => decide_eq_true ((of_decide_eq_true m).trans lt))
  have high := MarkerGap.readWhile_spec (accept true hi) b (List.pairwise_append.mp asc).2.1
    (fun _ _ lt m => decide_eq_true (lt.le.trans (of_decide_eq_true m)))
  change l.taken=_ ∧ l.rest=_ at low
  change r.taken=_ ∧ r.rest=_ at high
  obtain ⟨prior,inside,next⟩ := unique_slice at_ sort cut (by
      intro p m
      simp [low.2,accept] at m
      exact m.2) (by
      intro p m
      simp [middle,low.1,high.1,accept] at m
      rcases m with ⟨u,v⟩|u|⟨u,v⟩
      · exact ⟨v,left p u⟩
      · exact center p u
      exact ⟨right p u,v⟩) (by
      intro p m
      simp [high.2,accept] at m
      exact m.2) cursor
  have costL : l.visits=l.taken.length+1 := (MarkerGap.readWhile_cost ..).2
  have costR : r.visits=r.taken.length+1 := (MarkerGap.readWhile_cost ..).2
  refine ⟨by simpa using prior,inside,next,?_⟩
  rw [inside,costL,costR]
  simp only [middle,List.length_append,List.length_reverse]
  omega

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
