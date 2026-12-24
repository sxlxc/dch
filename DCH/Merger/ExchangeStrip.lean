module

public import DCH.Merger.ExchangeGeometry
public import DCH.Merger.ReestablishReverseMarks
public import DCH.Merger.MarkerScheduleReverse
public import DCH.Merger.MarkerScheduleForward
import Mathlib.Tactic

/-! Transfer the marker index at the ends of a strip. An equality at a
boundary can occur only on the forward list. Both descriptions include
the selection tests and all internal crossings. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

structure Strip (e f : X) (x y : Y) : Prop extends Geometry S T G K where
  lo : x.point=e.point
  hi : y.point=f.point
  width : e.point.1<f.point.1

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
    {s : Sites table (.equality e) (.equality f)} {r : Opposite (K:=K) other s.bands}
    {t : Sites other (.equality x) (.equality y)} {u : Opposite (K:=G) table t.bands}

namespace Strip
variable (w : Strip e f x y)
include w

theorem flip : Strip x y e f :=
  ⟨⟨by rw [Finset.union_comm]; exact w.gp,w.dis.symm,w.back,w.front⟩,w.lo.symm,w.hi.symm,
   by rw [w.lo,w.hi]; exact w.width⟩

theorem domains (z : ℝ) (pos : z∈Icc e.point.1 f.point.1) :
    InnerSpan (UpperChain S) z ∧ InnerSpan (UpperChain T) z :=
  ⟨e.span_pair f pos,x.span_pair y (by rwa [w.lo,w.hi])⟩

theorem forward : RoofSite S T A G e.point.1 f.point.1 :=
  RoofSite.on_domains w.gp w.dis w.front w.domains

theorem swapped : RoofSite T S B K e.point.1 f.point.1 :=
  RoofSite.on_domains w.flip.gp w.dis.symm w.back (fun _ m => (w.domains _ m).symm)

theorem index (s : Sites table (.equality e) (.equality f)) {z : Point}
    (pos : z.1∈Icc e.point.1 f.point.1) (both : z∈upperHull S ∧ z∈upperHull T) :
    z∈fields s.certs s.equalities :=
  Finset.mem_union_right _ ((s.front_index w.forward w.width w.gp w.dis w.front w.domains pos).mpr both)

theorem inclusion (rv : Opposite (K:=G) table t.bands) (same : s.certs=rv.selections) :
    fields rv.selections rv.crossings ⊆ fields s.certs s.equalities := by
  intro z mz
  have bounded := (t.reverse_schedule rv).bounded z (rv.marker_fields.symm ▸ mz)
  rw [SiteEnd.point,SiteEnd.point,w.lo,w.hi] at bounded
  rcases t.reverse_markers rv w.flip.forward w.back w.front
      (fun q pos => (w.flip.domains q pos).1) z mz with sel|⟨k,hit⟩
  · rw [same]
    exact Finset.mem_union_left _ sel
  · apply w.index s bounded
    rw [←hit]
    exact ⟨(front_unchanged w.back k.inner).mp k.facing,k.front⟩

theorem strict {z : ℝ} (pos : z∈Icc e.point.1 f.point.1) (neg : z∈reverseZone T S K) :
    roof (UpperChain S) z<roof (UpperChain A) z :=
  reverse_polarity w.swapped w.forward w.back w.front (w.domains z pos).2 pos neg

omit w in
private theorem clip_le {S T U : Finset Point} {G : Finset Shortcut} {l h z : ℝ}
    (model : RoofSite S T U G l h) (pos : z∈Icc l h) :
    roof (UpperChain U) z≤roof (UpperChain T) z := by
  have mem : (z,roof (UpperChain U) z)∈upperClosure U :=
    closure_iff_roof.mpr ⟨model.span pos,le_rfl⟩
  rw [model.clipped] at mem
  exact (closure_iff_roof.mp (mem_clippedRegion.mp mem).1).2

theorem distinguish (s : Sites table (.equality e) (.equality f)) {z : ℝ}
    (pos : z∈Icc e.point.1 f.point.1) (pass : z∈forwardZone S T G) :
    z∈reverseZone T S K ∨ ∃m∈fields s.certs s.equalities, m.1=z := by
  change roof (UpperChain S) z ≤ roof (UpperChain A) z at pass
  rcases lt_or_eq_of_le pass with lt|eq
  · exact .inl ((clip_le w.swapped pos).trans_lt (lt.trans_le (clip_le w.forward pos)))
  · obtain ⟨i,same⟩ := w.forward.equality_record (z:=(z,roof (UpperChain S) z)) ⟨pos,rfl,eq⟩
    exact .inr ⟨i.point,w.index s (by rw [same]; exact pos)
      ⟨i.front,(front_unchanged w.front i.inner).mp i.facing⟩,congrArg Prod.fst same⟩

end Strip

end Exchange

end DCH.Merger
