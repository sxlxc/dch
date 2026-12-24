module
public import DCH.Unified.Merger.TwoPhaseEngine.GuardedStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Historical PhysMergerStep Set
namespace Second
variable {S T U : Finset Point} {H : Finset Shortcut} {l r : ℝ}
  {W : EdgeWindows S U} {es : List (PhaseEvent S T H)}
  {bs : List (SiteBand S T H)} {n : ℕ}

theorem Fragments.dispatch (f : Fragments W l r bs es n) (g : RoofSite S T U H l r) :
    DispatchLog W l r es := by
  induction f with
  | nil => exact .empty ..
  | normal run width tail ih =>
    have first := (run.events (g.restrict le_rfl tail.span)).1.dispatchLog
    exact first.join (ih (g.restrict width le_rfl)) width tail.span
  | reverse _ _ _ width _ ih => exact (ih (g.restrict width.le le_rfl)).weaken width.le le_rfl

theorem Fragments.origins (f : Fragments W l r bs es n) (g : RoofSite S T U H l r) :
    PhaseEvent.selections es ⊆ siteOrigins bs := by
  induction f with
  | nil => simp [PhaseEvent.selections]
  | @normal _ p q s cells log rest more n run width tail ih =>
    have kept := (run.events (g.restrict le_rfl tail.span)).2.2.kept
    rw [siteOrigins_append,(CellTrace.normalized cells).2.1]
    simp only [PhaseEvent.selections,List.filterMap_append,List.toFinset_append]
    exact Finset.union_subset_union kept (ih (g.restrict width le_rfl))
  | reverse a b _ width _ ih =>
    change _ ⊆ siteOrigins ([_] ++ _)
    rw [siteOrigins_append]
    exact (ih (g.restrict width.le le_rfl)).trans Finset.subset_union_right

variable {τ : Params} {root : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {scan : StageSource root I J K G b flip p xs f}
  {a : Slab τ scan} {raw : List (Bands τ scan)}

theorem HistoryStack.turns (h : HistoryStack a raw) :
    h.events.length ≤ (PhaseEvent.selections h.events).card + 2*xs.length + 54 := by
  have fr := a.fr
  have oldDom := fun x m => And.intro (fr.domain x m).1 (span_before fr.shrink (fr.domain x m).2)
  have oldRoof := RoofSite.on_domains fr.oldGP fr.oldDis fr.cuts oldDom
  have width := a.w.faces.left.trans a.w.faces.right
  have prior := a.w.faces.part.live.tiling
  have gp := fr.gp
  rw [Finset.union_comm] at gp
  obtain ⟨fresh,eq,fee⟩ := fr.edit.new_equalities_bound gp fr.dis.symm
  let old := a.w.faces.part.live.bands
  let before := ((old.flatMap SiteBand.handles).map EdgeEquality.point).toFinset
  have size : before.card ≤ 2*old.length :=
    (List.toFinset_card_le _).trans (by rw [List.length_map];exact CellTrace.old_size old)
  have small : old.length ≤ 24 := a.aligned.length_eq.trans_le a.small
  have len : a.view.fresh.length = xs.length := by rw [a.fresh];simp [DisjointCoreFront.packet]
  have log := h.fragments.dispatch h.repaired.geometry.roofSite
  have cost := CellTrace.log_count log h.repaired.geometry.cuts (D:=before ∪ fresh) (by
    intro u col hs ht
    by_cases was : u ∈ upperHull ((painted τ I K).side b).toFinset
    · have named := (prior.exact_equalities oldRoof width fr.cuts fr.oldGP fr.oldDis oldDom col).mpr
        ⟨hs,was⟩
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr named))
    apply Finset.mem_union_right
    change u ∈ (fresh : Set Point)
    rw [eq]
    exact ⟨⟨ht,hs⟩,was⟩)
  have := Finset.card_union_le before fresh
  omega

end Second

end DCH.Unified.Merger.TwoPhaseEngine
