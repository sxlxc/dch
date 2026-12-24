module

public import DCH.Merger.GuardLanding
import Mathlib.Tactic

/-! A landing is local to any closed station interval that brackets its column, including at a shared endpoint. -/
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

variable {z e : SiteEnd S V H} {x : ℝ}

theorem Sites.Landing.left_iff (pre : Sites tab t i) (tail : Sites tab i y)
    (le : x≤ i.point.1) :
    (pre.append tail).Landing x z ↔ pre.Landing x z := by
  constructor
  · intro h
    refine ⟨?_,h.le,fun u m l => h.last u (by rw [Sites.append_records,←List.cons_append];exact List.mem_append_left _ m) l⟩
    have mem := h.mem
    rw [Sites.append_records,←List.cons_append] at mem
    exact (List.mem_append.mp mem).resolve_right (fun m => (tail.record_range z m).1.not_ge (h.le.trans le))
  intro h
  refine ⟨?_,h.le,?_⟩
  · rw [Sites.append_records,←List.cons_append]
    exact List.mem_append_left _ h.mem
  intro u m low
  rw [Sites.append_records,←List.cons_append] at m
  exact h.last _ ((List.mem_append.mp m).resolve_right fun m =>
    (tail.record_range u m).1.not_ge (low.trans le)) low

theorem Sites.Landing.right_iff (pre : Sites tab t i) (tail : Sites tab i y)
    (le : i.point.1≤x) :
    (pre.append tail).Landing x z ↔ tail.Landing x z := by
  have both (u : Old) (mem : u∈i::tail.records) : u∈t::(pre.append tail).records := by
    rw [Sites.append_records,←List.cons_append]
    rcases List.mem_cons.mp mem with rfl|mem
    · exact List.mem_append_left _ pre.last_record
    · exact List.mem_append_right _ mem
  have first (u : Old) (m : u∈t::pre.records) : u.point.1≤ i.point.1 :=
    (List.mem_cons.mp m).elim (fun eq => eq ▸ pre.order) (fun m => (pre.record_range _ m).2)
  constructor
  · intro h
    refine ⟨?_,h.le,fun u m l => h.last _ (both u m) l⟩
    have ge := h.last i (both _ List.mem_cons_self) le
    have mem := h.mem
    rw [Sites.append_records,←List.cons_append] at mem
    rcases List.mem_append.mp mem with m|m
    · exact List.mem_cons.mpr (.inl (SiteEnd.column_injective (le_antisymm (first _ m) ge)))
    · exact List.mem_cons_of_mem _ m
  intro h
  refine ⟨both _ h.mem,h.le,?_⟩
  intro u m low
  rw [Sites.append_records,←List.cons_append] at m
  rcases List.mem_append.mp m with m|m
  · exact (first _ m).trans (h.last i List.mem_cons_self le)
  · exact h.last _ (List.mem_cons_of_mem _ m) low

theorem Sites.Local.landing (part : all_.Local i j) (pos : x∈Icc i.point.1 j.point.1) :
    all_.Landing x z ↔ part.live.Landing x z := by
  conv_lhs => rw [part.same]
  rw [Sites.Landing.right_iff _ _ pos.1,Sites.Landing.left_iff _ _ pos.2]

theorem Sites.Local.before_landing (part : all_.Local i j) (le : x≤ i.point.1) :
    all_.Landing x z ↔ part.before.Landing x z := by
  conv_lhs => rw [part.same]
  rw [Sites.Landing.left_iff _ _ le]

theorem Sites.Local.after_landing (part : all_.Local i j) (ge : j.point.1≤x) :
    all_.Landing x z ↔ part.after.Landing x z := by
  conv_lhs => rw [part.same]
  rw [Sites.Landing.right_iff _ _ (part.live.order.trans ge),Sites.Landing.right_iff _ _ ge]

end Historical

end DCH.Merger
