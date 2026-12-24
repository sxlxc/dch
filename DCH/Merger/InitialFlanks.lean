module

public import DCH.Merger.InitialMarkers
import Mathlib.Tactic

/-! Localize a forward spacing test. If there is no crossing marker
inside the queried interval, two consecutive real gates flank it and
the creation algorithm already processed precisely that streak. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Seeding
open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

variable {ps : List (HeldSegment T G table)} {qs : List (HeldSegment S K other)}
  {i : EdgeEquality S T G} {j : EdgeEquality T S K}

open OracleArray TreeSplitter
variable {cs : List (PointCertificate S T G)} {arr last : ColumnArray (UpperChain S)}
  {work energy : ℕ} {s : Sites table (.equality e) (.equality f)}

theorem gate_range (w : Strip e f x y)
    (range : ∀ k : X,k.point.1∈Icc e.point.1 f.point.1) :
    ∀g∈gateList S T,g.point.1∈Icc e.point.1 f.point.1 := by
  intro g m
  obtain ⟨k,eq⟩ := gate_edge w.toGeometry (z:=g.point.1) ⟨g,m,rfl⟩
  exact eq ▸ range k

theorem flanks (w : Strip e f x y)
    (range : ∀ g∈gateList S T,g.point.1∈Icc e.point.1 f.point.1)
    (pos : l≤h) (bound : Icc l h ⊆ Icc e.point.1 f.point.1) (zone : Icc l h ⊆ forwardZone S T G)
    (miss : ¬ ∃ z∈fields s.certs s.equalities,z.1∈Icc l h) :
    ∃ a b,(a,b)∈neighbors (gateList S T) ∧ a.point.1<l ∧ h<b.point.1 ∧
      BetweenRoofs (UpperChain S) (UpperChain T) a b := by
  have empty_ (z) (m : z∈Icc l h) : ¬present (gateList S T) z := by
    rintro ⟨g,hg,rfl⟩
    exact miss ⟨_,w.index s (range _ hg) (Exterior.gate_contact hg),m⟩
  have start := bound (left_mem_Icc.mpr pos)
  have stop := bound (right_mem_Icc.mpr pos)
  obtain ⟨a,ha,ea⟩ := (gate_iff w (z:=e.point.1) ⟨le_rfl,w.width.le⟩).mpr (common w e ⟨le_rfl,w.width.le⟩)
  obtain ⟨b,hb,fb⟩ := (gate_iff w (z:=f.point.1) ⟨w.width.le,le_rfl⟩).mpr (common w f ⟨w.width.le,le_rfl⟩)
  let gates_ := (gateList S T).toFinset
  obtain ⟨p,mp,maxp⟩ := (gates_.filter (fun g => g.point.1≤l)).exists_max_image
    (fun g => g.point.1) ⟨a,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha,ea.le.trans start.1⟩⟩
  obtain ⟨q,mq,minq⟩ := (gates_.filter (fun g => h≤g.point.1)).exists_min_image
    (fun g => g.point.1) ⟨b,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb,stop.2.trans_eq fb.symm⟩⟩
  obtain ⟨pm,pl⟩ := Finset.mem_filter.mp mp
  obtain ⟨qm,hq⟩ := Finset.mem_filter.mp mq
  have hp := List.mem_toFinset.mp pm
  have hq' := List.mem_toFinset.mp qm
  have low := lt_of_le_of_ne pl (fun eq => empty_ l (left_mem_Icc.mpr pos) ⟨p,hp,eq⟩)
  have high := lt_of_le_of_ne hq (fun eq => empty_ h (right_mem_Icc.mpr pos) ⟨q,hq',eq.symm⟩)
  have absent (z) (m : z∈Ioo p.point.1 q.point.1) : ¬present (gateList S T) z := by
    rintro ⟨g,mg,rfl⟩
    have hit := List.mem_toFinset.mpr mg
    rcases le_total g.point.1 l with le|le
    · exact m.1.not_ge (maxp _ (Finset.mem_filter.mpr ⟨hit,le⟩))
    rcases le_total h g.point.1 with lt|lt
    · exact m.2.not_ge (minq _ (Finset.mem_filter.mpr ⟨hit,lt⟩))
    exact empty_ _ ⟨le,lt⟩ ⟨_,mg,rfl⟩
  have diff (z) (m : z∈Ioo p.point.1 q.point.1) :
      roof (UpperChain S) z≠roof (UpperChain T) z :=
    fun eq => absent _ m ((gate_iff w ⟨(range _ hp).1.trans m.1.le,m.2.le.trans (range _ hq').2⟩).mpr eq)
  have below : Below S T p.point.1 q.point.1 := by
    rcases polarity diff with yes|no
    · exact yes
    have mem : (l,roof (UpperChain A) l)∈upperClosure A := closure_iff_roof.mpr ⟨w.forward.span start,le_rfl⟩
    rw [discretize_exact] at mem
    exact ((no l ⟨low,pos.trans_lt high⟩).not_ge
      ((zone (left_mem_Icc.mpr pos) : roof (UpperChain S) l≤roof (UpperChain A) l).trans
       (closure_iff_roof.mp (mem_clippedRegion.mp mem).1).2)).elim
  obtain ⟨u,v,pair,same,same'⟩ := neighboring (gates_order w.gp w.dis)
    ((low.trans_le pos).trans high) ⟨_,hp,rfl⟩ ⟨_,hq',rfl⟩ absent
  refine ⟨u,v,pair,same.trans_lt low,high.trans_eq same'.symm,?_⟩
  unfold BetweenRoofs
  rw [same,same']
  exact below

end Seeding

end DCH.Merger
