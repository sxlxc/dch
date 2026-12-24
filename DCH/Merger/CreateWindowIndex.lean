module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowGuards
import Mathlib.Tactic

/-! Reconnect the extent lists at the two boundary links. Retained rows keep their previous order and fresh extents lie strictly inside the changed interval. -/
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

variable {o : Result} {cs : List CutGuard}

theorem Installed.location (out : Installed Z E gs mid (o,cs)) (built : cs=o.index)
    (plan : MarkerSchedule Z a b E gs) {g} (mem : g∈cs) :
    g∈mid ∨ Icc g.lo g.hi⊆Ioo a b := by
  have geom := out.index.geometry g mem
  rw [built,Result.index,List.mem_merge] at mem
  rcases mem with saved|new_
  · exact Or.inl (out.origins.sub.subset saved)
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp new_
    obtain ⟨m,mm,eq⟩ := (out.origins.chords k).mp hk
    have spec := guardedCut_spec m E (plan.clear _ mm)
    dsimp only at spec
    rw [eq] at spec
    right
    rw [←geom]
    exact spec.2.2.2.1.trans (gap_between plan mm)

theorem Window.join_order (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (ord : Ordered (l++mid++r)) (out : Installed Z E gs mid (o,cs)) (built : cs=o.index) :
    Ordered (l++cs++r) := by
  obtain ⟨old,rr,lr⟩ := List.pairwise_append.mp ord
  obtain ⟨ll,_,lm⟩ := List.pairwise_append.mp old
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨ll,out.index.order,?_⟩,rr,?_⟩
  · intro h left g mg
    rcases out.location built plan mg with member|inner
    · exact lm _ left _ member
    · exact (w.before _ left).trans (inner (show g.lo∈Icc g.lo g.hi from ⟨le_rfl,g.width⟩)).1
  · intro g mg h right
    rcases List.mem_append.mp mg with left|mg
    · exact lr g (List.mem_append_left _ left) h right
    rcases out.location built plan mg with member|inner
    · exact lr g (List.mem_append_right _ member) h right
    · exact (inner (show g.hi∈Icc g.lo g.hi from ⟨g.width,le_rfl⟩)).2.trans (w.after_ _ right)

theorem Window.join {K : Finset Shortcut} (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (old : Extents T K (l++mid++r)) (out : Installed Z E gs mid (o,cs)) (built : cs=o.index) :
    Extents T (wings l r ∪ o.family) (l++cs++r) := by
  refine ⟨w.join_order plan old.order out built,?_,?_⟩
  · intro k
    have member : k∈o.family ↔ ∃g∈cs,g.cut=k := out.index.members _
    simp only [Finset.mem_union,wings,List.mem_toFinset,List.mem_map,member,List.mem_append]
    grind
  · intro g m
    rcases List.mem_append.mp m with pre|right
    · rcases List.mem_append.mp pre with left|new_
      · exact old.geometry _ (List.mem_append_left _ (List.mem_append_left _ left))
      · exact out.index.geometry _ new_
    · exact old.geometry _ (List.mem_append_right _ right)

theorem Window.spacing (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (sep : (renewed gs.toFinset (shield l r E) : Set Shortcut).PairwiseDisjoint
      (fun k => k.extent (upperClosure T))) :
    SpliceView.SpacedOn T (renewed gs.toFinset (shield l r E)) E Z := by
  intro u vu x vx y vy z vz v vv ux xy yz zv zone left right
  by_contra miss
  have lt := ux.trans xy
  have gt := yz.trans zv
  obtain ⟨m,mm,lo,hi⟩ := plan.middle lt gt (zone ⟨lt.le,gt.le⟩) left right miss
  exact renewed_gap_spacing (List.mem_toFinset.mpr mm) sep (w.clear plan _ mm)
    vu vx vy vz vv ux xy yz zv ⟨lo,hi⟩

end CreateShortcuts

end DCH.Merger
