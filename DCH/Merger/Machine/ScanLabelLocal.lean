module

public import DCH.Merger.ScanContact
public import DCH.Merger.Machine.ScanSourceColumns

/-! Locality of the merge labels. Outside the two guards all
old labels survive. A single successor of the right guard suffices for
the inclusive upper endpoint of the new interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay CertificateDifference Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {G : Finset Shortcut} {L : List Point} {q : Point}
  {xs ys : List Physical.Cell} {a b : Physical.Cell}

namespace NamesAt

variable {u v : Physical.Cell} {z : EdgeNames} {pre post : List Physical.Cell}

theorem tail (old : NamesAt (xs++ys) q z) : NamesAt ys q z := by
  intro a b edge pos
  apply old a b _ pos
  obtain ⟨l,r,h,k⟩ := edge
  exact ⟨xs++l,r,by simp only [List.append_assoc,h],k⟩

private theorem lower {c : Physical.Cell} (ord : sortedCells (u::xs))
    (m : c∈u::xs) : u.point.1≤c.point.1 := by
  rcases List.mem_cons.mp m with rfl|mc
  · rfl
  exact ((List.pairwise_cons.mp ord).1 _ mc).le

theorem after (old : NamesAt (u::post) q z)
    (ord : sortedCells (pre++u::post)) (outside : u.point.1≤q.1) : NamesAt (pre++u::post) q z := by
  induction pre with
  | nil => exact old
  | cons a pre ih =>
    have ord' : sortedCells (pre++u::post) := (List.pairwise_cons.mp ord).2
    have h := ih ord'
    cases pre with
    | nil => exact next_names h outside
    | cons c pre =>
      apply next_names h
      exact (lower ord' (List.mem_cons_of_mem c (List.mem_append_right _ List.mem_cons_self))).trans outside

private theorem shift {a : Physical.Cell} (src : Sweep.SourceEdge (pre++u::post) a b)
    (ord : sortedCells (pre++u::post)) (lt : a.point.1<u.point.1) :
    Sweep.SourceEdge (pre++u::ys) a b := by
  induction pre with
  | nil => exact (lt.not_ge (lower ord src.members.1)).elim
  | cons c pre ih =>
    rcases source_cons src with ⟨rfl,h⟩|tail_
    · refine ⟨[],pre++u::ys,rfl,?_⟩
      cases pre <;> exact h
    exact (ih tail_ (List.pairwise_cons.mp ord).2).cons c

theorem before (old : NamesAt (pre++u::xs) q z)
    (ord : sortedCells (pre++u::ys)) (outside : q.1<u.point.1) : NamesAt (pre++u::ys) q z :=
  fun a b edge pos => old a b (shift edge ord (pos.1.trans_lt outside)) pos

theorem finish (old : NamesAt (pre++v::post.head?.toList) q z)
    (ord : sortedCells (pre++v::post)) (last : q.1≤v.point.1) : NamesAt (pre++v::post) q z := by
  rcases last.eq_or_lt with eq|lt
  · apply after _ ord eq.ge
    have part := tail old
    cases post with
    | nil => exact part
    | cons c rest =>
      intro a b edge pos
      rcases source_cons edge with ⟨rfl,h⟩|later
      · exact part _ _ ⟨[],[c],rfl,h⟩ pos
      have sorted : sortedCells (v::c::rest) := (List.pairwise_append.mp ord).2.1
      exact (pos.1.not_gt (eq.trans_lt ((List.pairwise_cons.mp sorted).1 _ later.members.1))).elim
  exact before old ord lt

theorem middle (done : NamesAt (u::xs++v::post.head?.toList) q z)
    (ord : sortedCells (pre++(u::xs++v::post))) (within : q.1∈Set.Icc u.point.1 v.point.1) :
    NamesAt (pre++(u::xs++v::post)) q z := by
  have h := finish done (List.pairwise_append.mp ord).2.1 within.2
  exact after h ord within.1

end NamesAt

end DCH.Merger.Physical.PaperReplace.EqualityIndex
