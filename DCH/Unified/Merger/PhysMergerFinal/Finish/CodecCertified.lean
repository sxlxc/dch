module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSpacing
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Conditions
import Mathlib.Tactic

/-! Certification, marker spacing and guard colors on the actual charged deep edit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open TwoPhaseEngine

include w

theorem Repaired.plain (old : Guarded x I K) :
    ∀ᶠ τ in levels,
      (∀ d, Ordinary (Codec.candidate x y ll rr stream) τ (painted τ J G) d) ∧
      ∀ d, ∀ z ∈ (Codec.candidate x y ll rr stream).archive d, z.owner = none →
        ∀ U H, Stamp.Guards τ ((painted τ J G).side d).toFinset U H z := by
  have inside := w.prepared.inside
  filter_upwards [w.covers,old,TieBookWrapper.padded inside.call.pivot.2.2.2 G,
    inside.layout.logical.cert,inside.call.geometry] with τ cover guarded pad cert step
  obtain ⟨view,⟨guard⟩,m⟩ := cover
  have same := ticket_other step.1 (by simp : (!b) ≠ b)
  obtain ⟨pair,protected_⟩ := m.pair guard.pair (by
    intro z mem
    obtain ⟨mz,plain⟩ := List.mem_filter.mp mem
    exact guarded b z (Data.mem_serial.mp mz) (by simpa using plain) _ _)
  have paired : History.Paired τ (painted τ J G) (Codec.candidate x y ll rr stream) b := by
    rw [History.Paired,candidate_plain,candidate_plain]
    change Nonempty (History.Pair _ _ _ (y.family τ b) (y.family τ (!b)) _ _)
    rw [inside.buried.family w.prepared.model,inside.buried.family w.prepared.model]
    exact pair
  constructor
  · intro d
    refine ⟨Border.restore_pair paired (pad.legal.side_canonical _) (pad.legal.side_canonical _) d,?_⟩
    change ArchiveSpacing _ _ _ (y.family τ (!d))
      (((x.archive d).map (revise ll rr)).filter _)
    rw [inside.buried.family w.prepared.model,revise_ordinary]
    have spaced := (cert.directions d).spaced
    by_cases side : d = b
    · subst d
      rw [←same] at spaced
      exact m.reverse_spacing (m.prelude guard) spaced
    rw [show d = !b by cases d <;> cases b <;> first | contradiction | rfl,Bool.not_not]
    rw [show d = !b by cases d <;> cases b <;> first | contradiction | rfl,Bool.not_not,←same] at spaced
    exact m.spaced spaced
  intro d z mz off U H
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp mz
  have clear : z.owner = none := by simpa [revise] using off
  rw [revise_plain _ _ _ clear]
  by_cases side : d = b
  · subst d
    exact protected_ z (plain_iff mem clear) U H
  rw [ticket_other step.1 side]
  exact guarded d z mem clear U H

theorem Repaired.cert (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
    (old : Guarded x I K) (free : x.Unanchored) :
    (∀ᶠ τ in levels, Certificate τ (painted τ J G) (Codec.candidate x y ll rr stream)) ∧
      Guarded (Codec.candidate x y ll rr stream) J G := by
  have ordinary_ := w.plain (stream:=stream) old
  exact ⟨w.certificate pro free (ordinary_.mono fun _ p => p.1),ordinary_.mono fun _ p => p.2⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
