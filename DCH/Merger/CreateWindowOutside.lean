module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowFrame
import Mathlib.Tactic

/-! Transfer all outside vertices and boundary contacts, including the two limit columns. This argument uses strictness at the point and needs no search for adjacent cuts. -/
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

variable {K : Finset Shortcut} {p : Point}
local notation "old_" => clippedRegion (upperClosure T) H
local notation "new_" => clippedRegion (upperClosure T) K

theorem Changes.strict (d : Changes T H K a b) (off : p.1∉Ioo a b) (here : p∈upperClosure T) :
    ∀k∈H \ K,p.2<k.height p.1 := by
  intro k m
  obtain ⟨km,kn⟩ := Finset.mem_sdiff.mp m
  by_contra! bad
  obtain ⟨q,le,h⟩ := here
  exact off (d.retired k km kn (show p.1∈k.extent (upperClosure T) from ⟨q,bad.trans le,h⟩))

theorem Changes.member (d : Changes T H K a b) (off : p.1∉Ioo a b) (here : p∈old_) : p∈new_ := by
  obtain ⟨mem,cut⟩ := mem_clippedRegion.mp here
  refine mem_clippedRegion.mpr ⟨mem,fun k m => ?_⟩
  by_cases h : k∈H
  · exact cut k h
  exact (d.symm.strict off mem _ (Finset.mem_sdiff.mpr ⟨m,h⟩)).le

theorem Changes.vertex (d : Changes T H K a b) (off : p.1∉Ioo a b)
    (here : p∈ClippedChain T H) : p∈ClippedChain T K := by
  have sub : clippedRegion new_ (H \ K)⊆old_ := by
    intro q mq
    obtain ⟨m,cut⟩ := mem_clippedRegion.mp mq
    obtain ⟨base,stored⟩ := mem_clippedRegion.mp m
    refine mem_clippedRegion.mpr ⟨base,fun k mk => ?_⟩
    by_cases h : k∈K
    · exact stored _ h
    exact cut _ (Finset.mem_sdiff.mpr ⟨mk,h⟩)
  have strict := d.strict off here.1.1
  exact extreme_of_strict_cuts (convex_clippedRegion (convex_upperClosure T) K)
    ⟨mem_clippedRegion.mpr ⟨d.member off here.1,fun k m => (strict k m).le⟩,
      fun _ x _ y => here.2 (sub x) (sub y)⟩ strict

theorem Changes.inside (d : Changes T H K a b) (off : p.1∉Ioo a b)
    (here : p∈interior old_) : p∈interior new_ := by
  let W := ⋂ k∈K \ H,{q : Point | q.2<k.height q.1}
  have open_ : IsOpen W := isOpen_biInter_finset fun k _ =>
    isOpen_lt continuous_snd (k.continuous_height.comp continuous_fst)
  have within : p∈W := mem_iInter₂.mpr (d.symm.strict off (interior_subset here).1)
  refine mem_interior.mpr ⟨interior old_ ∩ W,?_,isOpen_interior.inter open_,here,within⟩
  intro q m
  obtain ⟨base,stored⟩ := mem_clippedRegion.mp (interior_subset m.1)
  refine mem_clippedRegion.mpr ⟨base,fun k mk => ?_⟩
  by_cases h : k∈H
  · exact stored _ h
  exact le_of_lt (mem_iInter₂.mp m.2 k (Finset.mem_sdiff.mpr ⟨mk,h⟩))

theorem Changes.front (d : Changes T H K a b) (off : p.1∉Ioo a b)
    (here : p∈frontier old_) : p∈frontier new_ := by
  have closed : IsClosed old_ := (isClosed_upperClosure T).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
  exact ⟨subset_closure (d.member off (closed.closure_eq ▸ here.1)),
    fun h => here.2 (d.symm.inside off h)⟩

end CreateShortcuts

end DCH.Merger
