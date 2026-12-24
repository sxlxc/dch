module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowReplay
import Mathlib.Tactic

/-! Install an already scanned middle on the live suffix. Every deleted and inserted extent lies strictly inside the scan, and the two endpoint fields are updated on that same index. -/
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

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

variable {o : Result × List CutGuard} {edge : Fields}

theorem Installed.replay_changes (out : Installed Z E gs mid o) (built : o.2=o.1.index)
    (plan : MarkerSchedule Z a b E gs)
    (w : Window a b l mid r) (idx : Extents T K (l++mid++r))
    (pr : ∀g∈mid,g.cut∈H)
    (low : MarkedColumn E a) (high : MarkedColumn E b) :
    Changes T K (wings l r ∪ o.1.family) a b := by
  constructor
  · intro k m gone
    obtain ⟨g,mg,rfl⟩ := (idx.members _).mp m
    have member : g∈mid := by
      simp only [List.mem_append] at mg
      rcases mg with (left|m)|right
      · exact (gone (Finset.mem_union_left _ (wing_mem (List.mem_append_left _ left)))).elim
      · exact m
      · exact (gone (Finset.mem_union_left _ (wing_mem (List.mem_append_right _ right)))).elim
    have none {x} (mark : MarkedColumn E x) (hit : x∈Icc g.lo g.hi) : False := by
      obtain ⟨p,mp,rfl⟩ := mark
      have stored := (Finset.mem_filter.mpr ⟨pr _ member,p,mp,(idx.geometry _ mg).symm ▸ hit⟩ :
        g.cut∈guarded T H E)
      exact gone (Finset.mem_union_right _ (out.geometry.symm ▸ Finset.mem_union_left _ stored))
    rw [idx.geometry g mg]
    obtain ⟨hb,ha⟩ := w.meets _ member
    exact fun _ h => ⟨lt_of_not_ge (fun e => none low ⟨h.1.trans e,ha⟩),
      lt_of_not_ge (fun e => none high ⟨hb,e.trans h.2⟩)⟩
  · intro k new born
    have mem := (Finset.mem_union.mp new).resolve_left (fun h => born (wing_live idx h))
    obtain ⟨g,mg,rfl⟩ := (out.index.members _).mp mem
    rw [out.index.geometry g mg]
    obtain ⟨cut,guards⟩ := o
    exact (out.location built plan mg).resolve_left fun m =>
      born ((idx.members _).mpr ⟨g,(Window.sub ..).subset m,rfl⟩)

def Active (S T : Finset Point) (K : Finset Shortcut) :=
  ∀k∈K,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)

structure ExtentStore (S T : Finset Point) (K : Finset Shortcut) (next : List CutGuard) (edge : Fields) : Prop where
  active : Active S T K
  index : Extents T K next
  inc : Incidences next edge

theorem Installed.commit (out : Installed Z E gs mid o) (built : o.2=o.1.index)
    (plan : MarkerSchedule Z a b E gs)
    (w : Window a b l mid r) (old : ExtentStore S T K (l++mid++r) edge) :
    ExtentStore S T (wings l r ∪ o.1.family) (l++o.2++r) (patchLinks edge mid o.2).ret := by
  obtain ⟨result,cs⟩ := o
  have idx := w.join plan old.index out built
  refine ⟨?_,idx,((w.change cs).update old.index.order idx.order old.inc).1⟩
  intro k mk
  exact (Finset.mem_union.mp mk).elim (fun m => old.active _ (wing_live old.index m)) (out.active k)

end CreateShortcuts

end DCH.Merger
