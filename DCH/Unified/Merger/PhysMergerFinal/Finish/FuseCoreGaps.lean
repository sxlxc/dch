module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDensity
public import DCH.Merger.CreateForwardTransfer
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open CreateShortcuts Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}

/-- Cells and shared selected ends of an open interval. -/
def coreGaps : {p q : SiteEnd S T H} → Sites tab p q → List (MarkerGap S T H)
  | _,_,.done _ => []
  | _,_,@Sites.step _ _ _ _ _ j _ c rest => c.markerGaps ++
      (match rest with
        | .done _ => []
        | .step _ _ => j.own ++ coreGaps rest)

theorem core_extends (s : Sites tab p q) : (p.own ++ coreGaps s).Sublist s.markerGaps := by
  induction s with
  | done => simp [coreGaps,Sites.markerGaps]
  | @step i j k cell rest ih =>
    rw [coreGaps.eq_def,Sites.markerGaps,List.append_assoc]
    apply List.Sublist.append_left
    apply List.Sublist.append_left
    cases rest with
    | done => exact List.nil_sublist _
    | step => exact ih

theorem core_subset (s : Sites tab p q) : (coreGaps s).Sublist s.markerGaps :=
  List.Sublist.trans (List.sublist_append_right _ _) (core_extends s)

theorem core_missing (s : Sites tab p q) (hit : m ∈ s.markerGaps) :
    m ∈ p.own ∨ m ∈ q.own ∨ m ∈ coreGaps s := by
  induction s with
  | done => exact .inl hit
  | @step i j k cell rest ih =>
    rw [Sites.markerGaps,List.append_assoc] at hit
    rw [coreGaps.eq_def]
    rcases List.mem_append.mp hit with start | hit
    · exact .inl start
    rcases List.mem_append.mp hit with a | b
    · exact .inr (.inr (List.mem_append_left _ a))
    rcases ih b with start | end_ | core
    · cases rest with
      | done => exact .inr (.inl start)
      | step => exact .inr (.inr (List.mem_append_right _ (List.mem_append_left _ start)))
    · exact .inr (.inl end_)
    cases rest with
    | done => contradiction
    | step => exact .inr (.inr (List.mem_append_right _ (List.mem_append_right _ core)))

theorem between_marks {s : Sites tab p q} {i j : SiteEnd S T H} (w : s.Local i j)
    (hit : m ∈ w.live.markerGaps) :
    m.lo ∈ s.markerSet ∧ m.hi ∈ s.markerSet ∧ ∀ z ∈ s.markerSet, z.1 ∉ m.slab := by
  have plan := w.live.schedule
  obtain ⟨low,high⟩ := plan.ends _ hit
  refine ⟨w.live_marks low,w.live_marks high,?_⟩
  intro z mz inside
  rw [w.markers] at mz
  apply plan.clear _ hit z _ inside
  rcases Finset.mem_union.mp mz with before | other
  · have owner := w.before.near_tail before
    rcases lt_or_ge i.toLeft.1 z.1 with l | l
    · exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr List.mem_cons_self,owner l⟩
    exact (inside.1.not_ge (l.trans (plan.bounded _ low).1)).elim
  rcases Finset.mem_union.mp other with live | later
  · exact live
  rcases lt_or_ge z.1 j.toRight.1 with r | r
  · exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr w.live.last_record,
      w.after.near_head later r⟩
  exact (inside.2.not_ge ((plan.bounded _ high).2.trans r)).elim

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
