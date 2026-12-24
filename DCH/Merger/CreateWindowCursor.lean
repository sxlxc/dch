module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowIndex
import Mathlib.Tactic

/-! Start at the first extent that can meet the repair interval and stop at the first extent strictly to its right. The suffix is shared. -/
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

open MarkerRead (Row walk Reads)

def collect (b : ℝ) : List CutGuard → TimeM ℕ (List CutGuard × List CutGuard)
  | [] => do
    TimeM.tick 1
    pure ([],[])
  | g::gs => do
    TimeM.tick 5
    if b<g.lo then
      pure ([],g::gs)
    else
      let (pre,tail) ← collect b gs
      TimeM.tick 3
      pure (g::pre,tail)

theorem collect_correct (inside : ∀g∈mid,g.lo≤b) (stop : ∀g∈r,b<g.lo) :
    (collect b (mid++r)).ret=(mid,r) ∧ (collect b (mid++r)).time≤8*mid.length+5 := by
  induction mid with
  | nil =>
    cases r with
    | nil => simp [collect]
    | cons g gs => simp [collect,stop g List.mem_cons_self]
  | cons g gs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp inside
    obtain ⟨eq,paid⟩ := ih rest
    simp [collect,first.not_gt,eq]
    omega

/-- The executable result contains only the replacement rows. The two
outside lists stay in place. The final tick covers the two link changes,
their back links and the header update. -/
def renew (b : ℝ) (cursor : List CutGuard) (rows : List Row) (blocks : List Block) :
    TimeM ℕ (Result × List CutGuard) := do
  let (ms,xs) ← walk rows
  let (old,_) ← collect b cursor
  let out ← batch old ms xs blocks
  TimeM.tick 12
  pure out

variable {rows : List Row}

structure Renewed (Z : Set ℝ) (E : Finset Point) (gs : List (MarkerGap S T H))
    (l mid r : List CutGuard) (out : Result × List CutGuard) : Prop where
  localRun : Installed Z E gs mid out
  writes : out.2=out.1.index
  geometry : wings l r ∪ out.1.family=renewed gs.toFinset (shield l r E)
  active : ∀k∈wings l r ∪ out.1.family,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)
  separate : (↑(wings l r ∪ out.1.family) : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))
  anchors : ∀p∈E,p∈frontier (clippedRegion (upperClosure T) H) →
    p∈frontier (clippedRegion (upperClosure T) (wings l r ∪ out.1.family))
  spacing : SpliceView.SpacedOn T (wings l r ∪ out.1.family) E Z
  index : Extents T (wings l r ∪ out.1.family) (l++out.2++r)

theorem Window.result (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (input : Input T H E gs (l++mid++r) ms blocks)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := batch mid ms (pairs gs) blocks
    Renewed Z E gs l mid r out.ret ∧
    out.time≤236*blocks.length+36*ms.length+80*gs.length+117*mid.length+57 := by
  let out := (batch mid ms (pairs gs) blocks).ret
  have built : out.2=out.1.index := by dsimp only [out];rw [batch_data]
  obtain ⟨local_,paid⟩ := w.run plan input active sep
  have geometry : wings l r ∪ out.1.family=renewed gs.toFinset (shield l r E) :=
    (congrArg (wings l r ∪ ·) local_.geometry).trans (w.geometry plan input.index sep)
  have clear (m) (mm : m∈gs.toFinset) := w.clear plan m (List.mem_toFinset.mp mm)
  obtain ⟨good,apart⟩ := renewed_valid gs.toFinset (shield l r E) active sep
    (disjoint_of_ordered plan.sorted) clear
  refine ⟨⟨local_,built,geometry,?_,?_,?_,?_,?_⟩,paid⟩
  · rw [geometry];exact good
  · rw [geometry];exact apart
  · rw [geometry]
    exact fun p m => renewed_frontier _ _ clear (show p∈shield l r E from Finset.mem_union_left _ m)
  · rw [geometry];exact w.spacing plan apart
  · exact w.join plan input.index (o:=out.1) (cs:=out.2) local_ built

end CreateShortcuts

end DCH.Merger
