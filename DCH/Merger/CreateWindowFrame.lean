module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowCursor
import Mathlib.Tactic

/-! A cut meeting a protected boundary column survives. The symmetric difference of the two families has support strictly inside the repair interval. -/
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

variable {K : Finset Shortcut} {o : Result × List CutGuard}

/-- When a shortcut reaches a limit of the scan, the corresponding column
is a marker. The limit itself need not be a site when no cut reaches it. -/
def Protected (T : Finset Point) (H : Finset Shortcut) (E : Finset Point) (x : ℝ) : Prop :=
  ∀k∈H,x∈k.extent (upperClosure T) → MarkedColumn E x

structure Changes (T : Finset Point) (H K : Finset Shortcut) (a b : ℝ) : Prop where
  retired : ∀k∈H,k∉K → k.extent (upperClosure T)⊆Ioo a b
  fresh : ∀k∈K,k∉H → k.extent (upperClosure T)⊆Ioo a b

theorem Changes.symm (h : Changes T H K a b) : Changes T K H a b := ⟨h.fresh,h.retired⟩

theorem Renewed.changes (result : Renewed Z E gs l mid r o)
    (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs) (index : Extents T H (l++mid++r))
    (low : Protected T H E a) (high : Protected T H E b) :
    Changes T H (wings l r ∪ o.1.family) a b := by
  constructor
  · intro k old gone
    obtain ⟨g,mg,rfl⟩ := (index.members _).mp old
    have none {x} (protect : Protected T H E x) (m : x∈Icc g.lo g.hi) : False := by
      have hit : x∈g.cut.extent (upperClosure T) := (index.geometry g mg).symm ▸ m
      obtain ⟨p,mp,eq⟩ := protect g.cut old hit
      apply gone
      rw [result.geometry]
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨old,p,Finset.mem_union_left _ mp,eq.symm ▸ hit⟩)
    have member : g∈mid := by
      simp only [List.mem_append] at mg
      rcases mg with (left|m)|right
      · exact (gone (Finset.mem_union_left _ (wing_mem (List.mem_append_left _ left)))).elim
      · exact m
      · exact (gone (Finset.mem_union_left _ (wing_mem (List.mem_append_right _ right)))).elim
    rw [index.geometry g mg]
    obtain ⟨hb,ha⟩ := w.meets _ member
    exact fun _ h => ⟨lt_of_not_ge (fun e => none low ⟨h.1.trans e,ha⟩),
      lt_of_not_ge (fun e => none high ⟨hb,e.trans h.2⟩)⟩
  · intro k new born
    obtain ⟨g,mg,rfl⟩ := (result.index.members _).mp new
    rw [result.index.geometry _ mg]
    have outside (m : g∈l++mid++r) : False := born ((index.members _).mpr ⟨_,m,rfl⟩)
    simp only [List.mem_append] at mg
    rcases mg with (left|m)|right
    · exact (outside (by simp [left])).elim
    · obtain ⟨u,cs⟩ := o
      exact (result.localRun.location result.writes plan m).resolve_left fun h => outside (by simp [h])
    · exact (outside (by simp [right])).elim

end CreateShortcuts

end DCH.Merger
