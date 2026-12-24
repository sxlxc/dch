module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowOutside
import Mathlib.Tactic

/-! An unmarked interval of five new vertices in a single polarity cannot meet the interior of the scan. No bounding markers local to the scan are required. -/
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

variable {o : Result × List CutGuard}

theorem Renewed.no_overlap (result : Renewed Z E gs l mid r o)
    (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    {u m y z e : Point}
    (hu : u∈ClippedChain T (wings l r ∪ o.1.family)) (hm : m∈ClippedChain T (wings l r ∪ o.1.family))
    (hy : y∈ClippedChain T (wings l r ∪ o.1.family)) (hz : z∈ClippedChain T (wings l r ∪ o.1.family))
    (he : e∈ClippedChain T (wings l r ∪ o.1.family))
    (um : u.1<m.1) (my : m.1<y.1) (yz : y.1<z.1) (ze : z.1<e.1)
    (zone : Icc u.1 e.1⊆Z) (miss : ¬∃p∈E,p.1∈Icc u.1 e.1) :
    ∀x∈Icc u.1 e.1,x∉Ioo a b := by
  intro x ix inner
  rcases plan.covers x inner (zone ix) with ⟨p,mp,col⟩|⟨g,mg,lo,hi⟩
  · exact miss ⟨p,mp,col.symm ▸ ix⟩
  have left : g.lo.1<u.1 := lt_of_not_ge (fun ge => miss ⟨_,(plan.ends _ mg).1,ge,lo.le.trans ix.2⟩)
  have right : e.1<g.hi.1 := lt_of_not_ge (fun le => miss ⟨_,(plan.ends _ mg).2,ix.1.trans hi.le,le⟩)
  have sep := result.separate
  rw [result.geometry] at hu hm hy hz he sep
  exact renewed_gap_spacing (List.mem_toFinset.mpr mg) sep (w.clear plan _ mg) hu hm hy hz he
    um my yz ze ⟨left,right⟩

theorem Renewed.all_contacts (result : Renewed Z E gs l mid r o)
    (same : Changes T H (wings l r ∪ o.1.family) a b)
    (partners : ∀p∈F,p.1∈Ioo a b → p∈E) :
    ∀p∈F,p∈frontier (clippedRegion (upperClosure T) H) →
      p∈frontier (clippedRegion (upperClosure T) (wings l r ∪ o.1.family)) := by
  intro p m h
  by_cases hit : p.1∈Ioo a b
  · exact result.anchors _ (partners p m hit) h
  exact same.front hit h

end CreateShortcuts

end DCH.Merger
