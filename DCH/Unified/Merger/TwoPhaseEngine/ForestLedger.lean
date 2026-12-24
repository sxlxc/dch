module
public import DCH.Unified.Merger.TwoPhaseEngine.ForestEvents
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H


open DisjointCore PerturbCmp DisjointCoreBack DCH.Merger.Physical BridgeCode
namespace Refine
variable {τ : Params} {js : List (Job S T H)} {ys : List SiteData}
  {es : List (PhaseEvent S T H)} {old new : Finset Point}

def RecordsSelections (τ : Params) (ys : List SiteData) (new : Finset Point) :=
  ∀ z ∈ ys, ∀ d ∈ [z.lo,z.hi], d.kind = .established → d.vertex.eval τ ∈ new

private theorem named {a : SiteEnd S T H} {d : BoundRec} {b : Bool} {c : Cert}
    (matches_ : d.matches τ b a) (m : c ∈ a.names)
    (saved : d.kind = .established → d.vertex.eval τ ∈ new) : c.origin ∈ new := by
  cases a with
  | equality => cases m
  | selected p =>
    obtain rfl := List.mem_singleton.mp m
    rw [←matches_.2.1]
    exact saved matches_.1

theorem kept {bs : List (StoredBand S T H)} (rows : List.Forall₂ (Matches τ) bs ys)
    (saved : RecordsSelections τ ys new) : storedOrigins bs ⊆ new := by
  intro z m
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  clear m
  induction rows with
  | nil => cases h
  | @cons a y bs ys row _ ih =>
    rw [List.flatMap_cons] at h
    rcases List.mem_append.mp h with head|tail
    · cases a with
      | inverted => cases head
      | normal p q s =>
        obtain ⟨lo,hi,_⟩ := row
        rcases List.mem_append.mp head with l|r
        · exact named lo l (saved y List.mem_cons_self _ List.mem_cons_self)
        exact named hi r (saved y List.mem_cons_self _ (by simp))
    exact ih (fun v m => saved v (.tail _ m)) tail

variable {I J : Inputs} {d b : Bool} {pivot : Point} {L : List Point}

theorem Forest.ledger (trace : Forest W τ js ys es) (sep : Separated js)
    (legal : LegalReplace I d pivot L) (edit : J = I.replace d pivot L)
    (source : S = (J.side b).toFinset) (target : T = (J.side (!b)).toFinset)
    (unused : ∀ j ∈ js, ∀ z ∈ upperVertices S, z.1 ∈ Ioo j.a.point.1 j.d.point.1 → z ∉ old)
    (saved : RecordsSelections τ ys new) :
    let A := PhaseEvent.selections es \ L.toFinset
    consumedOrigins I J L old new b A ∧ es.length ≤ A.card + L.length := by
  refine ⟨?_,?_⟩
  · clear sep
    induction trace with
    | nil => simp [consumedOrigins,PhaseEvent.selections]
    | @cons j js vs zs F log rest valid run rows _ ih =>
      have tail := ih (fun _ m => unused _ (.tail _ m))
        (fun _ m => saved _ (List.mem_append_left _ m))
      have head := run.consumed valid.2.1 legal edit source target
        (unused j List.mem_cons_self) (kept rows (fun _ m => saved _ (List.mem_append_right _ m)))
      intro z h
      obtain ⟨sel,missing⟩ := Finset.mem_sdiff.mp h
      rw [PhaseEvent.selections,List.filterMap_append,List.toFinset_append] at sel
      rcases Finset.mem_union.mp sel with a|a
      · exact tail _ (Finset.mem_sdiff.mpr ⟨a,missing⟩)
      exact head _ (Finset.mem_sdiff.mpr ⟨a,missing⟩)
  simpa using CellTrace.exclude_packet (n:=0) (events:=es) (by rw [trace.selected_count sep];omega) L

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
