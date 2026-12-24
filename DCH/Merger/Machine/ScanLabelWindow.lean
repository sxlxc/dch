module

public import DCH.Merger.AppliedClipStitch
public import DCH.Merger.ScanContact
public import DCH.Merger.Machine.ScanLabelLocal
public import DCH.Merger.Machine.ScanSourceTape

/-! Relabel just the new clipped center. Proof lists for the wings
are spliced without traversing them. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay CertificateDifference Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {G : Finset Shortcut} {L : List Point} {q : Point}
  {xs ys : List Physical.Cell} {a b : Physical.Cell}

open ApplyShortcuts

def labelCenter (u v : Physical.Cell) (fresh : List Physical.Cell) (after : Option Physical.Cell)
    (center : List Point) : TimeM ℕ (List EdgeNames) := do
  TimeM.tick 7
  labelView (u::fresh++v::after.toList) center

variable {u v old : Physical.Cell} {pre post : List Physical.Cell} {labels : List EdgeNames}
local notation "prior_" => pre++u::old::v::post
local notation "current_" => pre++(u::xs++v::post)

private theorem label_cut {left right : List Point}
    (tags : List.Forall₂ (NamesAt xs) (left++right) labels) :
    ∃ls rs,labels=ls++rs ∧ List.Forall₂ (NamesAt xs) left ls ∧ List.Forall₂ (NamesAt xs) right rs := by
  exact ⟨_,_,(List.take_append_drop left.length labels).symm,by simpa using List.forall₂_take left.length tags,
    by simpa using List.forall₂_drop left.length tags⟩

private theorem join_labels {l r : List Point} {a b : List EdgeNames}
    (left : List.Forall₂ (NamesAt xs) l a) (right : List.Forall₂ (NamesAt xs) r b) :
    List.Forall₂ (NamesAt xs) (l++r) (a++b) := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h ih

theorem label_window {front back center previous : List Point}
    (tags : List.Forall₂ (NamesAt (prior_)) (front++previous++back) labels)
    (ord : sortedCells (current_)) (up : sortedView center)
    (before : ∀p∈front,p.1<u.point.1) (after : ∀p∈back,v.point.1<p.1)
    (inside : ∀p∈center,p.1∈Set.Icc u.point.1 v.point.1) :
    let result := labelCenter u v xs post.head? center
    (∃ l was r, labels=l++was++r ∧ was.length=previous.length ∧
      List.Forall₂ (NamesAt (current_)) (front++center++back) (l++result.ret++r)) ∧
      result.ret.length=center.length ∧ result.time≤8*xs.length+12*center.length+32 := by
  obtain ⟨ab,right,out,first,z⟩ := label_cut tags
  obtain ⟨left,mid,fst,x,_y⟩ := label_cut first
  have lo : List.Forall₂ (NamesAt (current_)) front left :=
    names_lift x (fun q m _ h => NamesAt.before h ord (before q m))
  have hi : List.Forall₂ (NamesAt (current_)) back right := by
    apply names_lift z
    intro q m _ h
    have keep : NamesAt (v::post) q _ := NamesAt.tail (xs:=pre++[u,old]) (by simpa using h)
    have sorted : sortedCells ((pre++u::xs)++v::post) := by simpa [List.append_assoc] using ord
    simpa [List.append_assoc] using NamesAt.after keep sorted (after q m).le
  have short : sortedCells (u::xs++v::post.head?.toList) := by
    have prefix_ : (v::post.head?.toList).Sublist (v::post) := by cases post <;> simp
    exact List.Pairwise.sublist (prefix_.append_left (u::xs)) (List.pairwise_append.mp ord).2.1
  obtain ⟨newLabels,cost⟩ := labelView_exact _ _ short up
  have core : List.Forall₂ (NamesAt (current_)) center _ :=
    names_lift newLabels (fun q m _ h => NamesAt.middle h ord (inside q m))
  simp only [labelCenter,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick]
  refine ⟨⟨left,mid,right,by rw [out,fst],_y.length_eq.symm,join_labels (join_labels lo core) hi⟩,
    newLabels.length_eq.symm,?_⟩
  have one : post.head?.toList.length≤1 := by cases post.head? <;> simp
  simp only [List.length_append,List.length_cons] at cost
  omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
