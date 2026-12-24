module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinRelease
import Mathlib.Tactic

/-! Common prefixes and suffixes preserve eligible locators, with a single possible newly exposed successor. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

open DisjointCoreCreate
open Excursion (tags)
variable {x y : Data} {base : Heap} {v w : Loc} {ls rs : Tip.Register} {i : ℕ}
  {F : Loc → Loc} {l r l' r' : List Loc} {A : Inputs} {c : Columns}


theorem common_start (old : Graph y root h) (graph : Graph x i base)
    (past : y.lane d = l ++ r) (now : x.lane d = l.map F ++ r')
    (stable : ∀ z ∈ l, (F z).shortcut = z.shortcut) (m : v ∈ l) :
    Enabled y v ↔ Enabled x (F v) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  rw [List.append_assoc,List.cons_append] at past
  rw [List.map_append,List.map_cons,List.append_assoc,List.cons_append] at now
  rw [enabled_iff old past,enabled_iff graph now,stable _ m]
  by_cases hl : a = []
  · simp [hl]
  let u := a.getLast hl
  have hu : u ∈ a := List.getLast_mem hl
  have e : a = a.dropLast ++ [u] := (List.dropLast_append_getLast hl).symm
  rw [e,List.map_append,List.map_singleton,List.getLast?_concat,List.getLast?_concat]
  simp [stable u (List.mem_append_left _ hu)]

theorem common_next (old : Graph y root h) (graph : Graph x i base)
    (past : y.lane d = l ++ w :: v :: r) (now : x.lane d = l' ++ F w :: F v :: r')
    (stable : (F v).shortcut = v.shortcut)
    (prior : (F w).shortcut = none ∨ (F w).shortcut = w.shortcut) :
    (Enabled y v → Enabled x (F v)) ∧
      (Enabled x (F v) → Enabled y v ∨
        (w.shortcut = v.shortcut ∧ v.shortcut ≠ none ∧ (F w).shortcut ≠ w.shortcut)) := by
  have a : y.lane d = (l++[w]) ++ v :: r := by simpa using past
  have b : x.lane d = (l'++[F w]) ++ F v :: r' := by simpa using now
  rw [enabled_iff old a,enabled_iff graph b,List.getLast?_concat,List.getLast?_concat,stable]
  simp only [Option.some.injEq]
  rcases prior with hit|hit
  · rw [hit]
    by_cases hv : v.shortcut = none
    · simp [hv]
    by_cases hw : w.shortcut = v.shortcut
    · simp [hit,hw,hv,Ne.symm hv]
    simp [hit,hv,Ne.symm hv,hw]
  simp [hit]

def Extra (w v : Loc) (r : List Loc) :=
  v ∈ r.take 1 ∧ w.shortcut = v.shortcut ∧ v.shortcut ≠ none

theorem common_end (old : Graph y root h) (graph : Graph x i base)
    (past : y.lane d = l ++ w :: r) (now : x.lane d = l' ++ F w :: r.map F)
    (stable : ∀ z ∈ r, (F z).shortcut = z.shortcut)
    (prior : (F w).shortcut = none ∨ (F w).shortcut = w.shortcut) (m : v ∈ r) :
    (Enabled y v → Enabled x (F v)) ∧ (Enabled x (F v) → Enabled y v ∨
      (Extra w v r ∧ (F w).shortcut ≠ w.shortcut)) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  by_cases ha : a = []
  · subst a
    obtain ⟨go,back⟩ := common_next old graph past now (stable _ m) prior
    exact ⟨go,fun h => (back h).imp_right (fun e => ⟨⟨by simp,e.1,e.2.1⟩,e.2.2⟩)⟩
  let u := a.getLast ha
  have hu : u ∈ a := List.getLast_mem ha
  have e : a = a.dropLast ++ [u] := (List.dropLast_append_getLast ha).symm
  have p : y.lane d = (l ++ w::a.dropLast) ++ u::v::b := by
    rw [past,List.append_assoc,List.cons_append]
    conv_lhs => arg 2;arg 2;arg 1;rw [e]
    simp
  have q : x.lane d = (l' ++ F w::a.dropLast.map F) ++ F u::F v::b.map F := by
    rw [now,List.append_assoc,List.cons_append]
    conv_lhs => arg 2;arg 2;arg 2;arg 1;rw [e]
    simp
  have su := stable u (List.mem_append_left _ hu)
  obtain ⟨go,back⟩ := common_next old graph p q (stable _ m) (.inr su)
  exact ⟨go,fun h => .inl ((back h).resolve_right fun z => z.2.2 su)⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
