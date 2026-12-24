module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowRun
import Mathlib.Tactic

/-! The untouched prefix and suffix are protected in the specification by their left columns. These ghost columns never enter the executable marker stream. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

def wings (l r : List CutGuard) := ((l++r).map CutGuard.cut).toFinset

def shield (l r : List CutGuard) (E : Finset Point) :=
  E ∪ ((l++r).map (fun g => (g.lo,(0:ℝ)))).toFinset

theorem wing_mem {g : CutGuard} (m : g∈l++r) : g.cut∈wings l r :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,m,rfl⟩)

theorem wing_sub (l mid r : List CutGuard) : (l++r).Sublist (l++mid++r) :=
  (List.sublist_append_left l mid).append_right r

theorem wing_live (index : Extents T H (l++mid++r)) : wings l r⊆H := by
  intro k mk
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mk)
  exact (index.members _).mpr ⟨g,(wing_sub ..).subset m,rfl⟩

theorem Window.not_wing (w : Window a b l mid r) (index : Extents T H (l++mid++r))
    {k : Shortcut} (mk : k∈wings l r) {x : ℝ} (hx : x∈Icc a b) :
    x∉k.extent (upperClosure T) := by
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mk)
  rw [index.geometry g ((wing_sub ..).subset m)]
  exact w.outside m hx

theorem shield_guards (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    guarded T H (shield l r E)=wings l r ∪ guarded T H E := by
  ext k
  constructor
  · intro m
    obtain ⟨kh,p,pm,h⟩ := Finset.mem_filter.mp m
    rcases Finset.mem_union.mp pm with e|w
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨kh,p,e,h⟩)
    obtain ⟨g,gm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp w)
    have old := (wing_sub l mid r).subset gm
    have own : g.lo∈g.cut.extent (upperClosure T) :=
      (index.geometry _ old).symm ▸ (show g.lo∈Icc g.lo g.hi from ⟨le_rfl,g.width⟩)
    have eq : k=g.cut := by
      by_contra ne
      exact Set.disjoint_left.mp (sep kh (wing_live index (wing_mem gm)) ne) h own
    exact Finset.mem_union_left _ (eq.symm ▸ wing_mem gm)
  · intro m
    rcases Finset.mem_union.mp m with w|g
    · obtain ⟨u,um,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp w)
      refine Finset.mem_filter.mpr ⟨wing_live index w,(u.lo,0),
        Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,um,rfl⟩)),?_⟩
      rw [index.geometry u ((wing_sub ..).subset um)]
      exact ⟨le_rfl,u.width⟩
    · obtain ⟨h,p,e,hit⟩ := Finset.mem_filter.mp g
      exact Finset.mem_filter.mpr ⟨h,p,Finset.mem_union_left _ e,hit⟩

theorem gap_between (plan : MarkerSchedule Z a b E gs) {m} (mm : m∈gs) :
    m.slab⊆Ioo a b := Ioo_subset_Ioo (plan.bounded _ (plan.ends _ mm).1).1
      (plan.bounded _ (plan.ends _ mm).2).2

theorem Window.clear (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (m) (mm : m∈gs) (p) (pm : p∈shield l r E) : p.1∉m.slab := by
  rcases Finset.mem_union.mp pm with e|wm
  · exact plan.clear m mm p e
  obtain ⟨g,gm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp wm)
  exact fun h => w.outside gm (Ioo_subset_Icc_self (gap_between plan mm h)) ⟨le_rfl,g.width⟩

theorem Window.eligible (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (m) (mm : m∈gs) :
    m.eligible (guarded T H (shield l r E))=m.eligible (guarded T H E) := by
  rw [shield_guards index sep]
  apply List.filter_congr
  intro p pm
  have px := Ioo_subset_Icc_self (gap_between plan mm (mem_vertices.mp pm).2)
  simp only [decide_eq_decide]
  constructor
  · exact fun h k g => h k (Finset.mem_union_right _ g)
  · exact fun h k g => (Finset.mem_union.mp g).elim (fun m => w.not_wing index m px) (h _)

theorem Window.geometry (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    wings l r∪renewed gs.toFinset E=renewed gs.toFinset (shield l r E) := by
  dsimp only [renewed]
  rw [←Finset.union_assoc,←shield_guards index sep]
  congr 1
  apply Finset.biUnion_congr rfl
  intro m mm
  rw [guardedCut,guardedCut,w.eligible plan index sep _ (List.mem_toFinset.mp mm)]

end CreateShortcuts

end DCH.Merger
