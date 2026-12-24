module

public import DCH.Merger.CreateForwardWings
public import DCH.Merger.ReestablishArchiveSeparation
import Mathlib.Tactic

/-! Decompose the full marker field at a stored archive window, retaining the two markers of each shared boundary site. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

open CreateShortcuts
variable {after_ : Sites tab p q} {n : ℕ} {retained : Finset Shortcut}
local notation "a_" => Prod.fst (SiteEnd.toRight i)
local notation "b_" => Prod.fst (SiteEnd.toLeft j)
local notation "U" => discretize T H

theorem Sites.append_marks (s : Sites tab p q) (t : Sites tab q r) :
    (s.append t).markerSet=s.markerSet∪t.markerSet := by
  ext z
  have last_ := s.last_record
  simp only [markerSet,endMarks,Finset.mem_biUnion,List.mem_toFinset,Sites.append_records,
    List.mem_cons,List.mem_append,Finset.mem_union] at *
  grind

theorem Sites.Local.markers {x y : Endpoint} {s : Sites tab p q} (w : s.Local x y) :
    s.markerSet=w.before.markerSet∪(w.live.markerSet∪w.after.markerSet) :=
  (congrArg Sites.markerSet w.same).trans (by rw [Sites.append_marks,Sites.append_marks])

theorem Sites.near_head {z : Point} (s : Sites tab p q) (m : z∈s.markerSet) (left : z.1<p.toRight.1) :
    z∈p.marks := by
  obtain ⟨u,h,mem⟩ := Finset.mem_biUnion.mp m
  rcases List.mem_cons.mp (List.mem_toFinset.mp h) with rfl|later
  · exact mem
  have before := p.exits_ordered _ ((List.pairwise_cons.mp s.sorted_entries).1 _ later)
  exact (left.not_ge (before.trans ((u.own_schedule (Z:=∅)).bounded _ mem).1)).elim

theorem Sites.near_tail {z : Point} (s : Sites tab p q) (m : z∈s.markerSet) (right : q.toLeft.1<z.1) :
    z∈q.marks := by
  induction s with
  | done i => simpa [markerSet,endMarks,records] using m
  | @step i j k cell tail ih =>
    have union : (Sites.step cell tail).markerSet=i.marks∪tail.markerSet := by
      simp [markerSet,endMarks,records,Finset.biUnion_insert]
    rw [union] at m
    rcases Finset.mem_union.mp m with u|v
    · have first := (List.pairwise_cons.mp (Sites.step cell tail).sorted_entries).1
      have bound := i.exits_ordered k (first _ tail.last_record)
      exact (right.not_ge (((i.own_schedule (Z:=∅)).bounded _ u).2.trans bound)).elim
    exact ih v right

theorem Sites.Local.left_of {x y : Endpoint} {s : Sites tab p q} (w : s.Local x y)
    {z : Point} (m : z∈s.markerSet) (left : z.1<x.toRight.1) : z∈w.before.markerSet := by
  rw [w.same,Sites.append_marks] at m
  exact (Finset.mem_union.mp m).elim id fun u =>
    Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr w.before.last_record,
      (w.live.append w.after).near_head u left⟩

theorem Sites.Local.right_of {x y : Endpoint} {s : Sites tab p q} (w : s.Local x y)
    {z : Point} (m : z∈s.markerSet) (right : y.toLeft.1<z.1) : z∈w.after.markerSet := by
  rw [w.same,←Sites.append_assoc,Sites.append_marks] at m
  exact (Finset.mem_union.mp m).elim (fun u =>
    Finset.mem_biUnion.mpr ⟨y,List.mem_toFinset.mpr List.mem_cons_self,
      (w.before.append w.live).near_tail u right⟩) id

theorem Sites.Local.front_marks {x y : Endpoint} {s : Sites tab p q} (w : s.Local x y) :
    w.before.markerSet⊆s.markerSet :=
  w.markers.symm ▸ Finset.subset_union_left

theorem Sites.Local.live_marks {x y : Endpoint} {s : Sites tab p q} (w : s.Local x y) :
    w.live.markerSet⊆s.markerSet :=
  w.markers.symm ▸ Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right

theorem Sites.Local.back_marks {x y : Endpoint} {s : Sites tab p q} (w : s.Local x y) :
    w.after.markerSet⊆s.markerSet :=
  w.markers.symm ▸ Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right

end Historical

end DCH.Merger
