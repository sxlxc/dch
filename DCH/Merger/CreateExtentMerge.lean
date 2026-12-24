module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateShortcutStreak
public import DCH.Merger.ShortcutIndex
import Mathlib.Tactic

/-! Allocate an extent row for each new chord and merge the two sorted extent lists. The unprocessed suffix is shared. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts

def buildCuts : List Shortcut → TimeM ℕ (List CutGuard)
  | [] => do
    TimeM.tick 1
    pure []
  | k::ks => do
    TimeM.tick 12
    let tail ← buildCuts ks
    pure (CutGuard.fromVertices k::tail)

theorem buildCuts_cost (ks : List Shortcut) :
    (buildCuts ks).ret=ks.map CutGuard.fromVertices ∧ (buildCuts ks).time=12*ks.length+1 := by
  induction ks with
  | nil => simp [buildCuts]
  | cons k ks ih => simp [buildCuts,ih];omega

def mergeExtents (L R : List CutGuard) : TimeM ℕ (List CutGuard) :=
  match L,R with
  | [],rs => do
    TimeM.tick 1
    pure rs
  | ls,[] => do
    TimeM.tick 1
    pure ls
  | l::ls,r::rs => do
    TimeM.tick 9
    if startBefore l r then
      let rest ← mergeExtents ls (r::rs)
      pure (l::rest)
    else
      let rest ← mergeExtents (l::ls) rs
      pure (r::rest)
termination_by L.length+R.length

theorem mergeExtents_cost (L R : List CutGuard) :
    (mergeExtents L R).ret=L.merge R startBefore ∧
    (mergeExtents L R).time≤9*(L.length+R.length)+1 := by
  match L,R with
  | [],rs => simp [mergeExtents]
  | l::ls,[] => simp [mergeExtents]
  | l::ls,r::rs =>
    rw [List.cons_merge_cons]
    by_cases first : startBefore l r=true
    · have ih := mergeExtents_cost ls (r::rs)
      simp [mergeExtents,first,ih.1]
      simp only [List.length_cons] at ih
      omega
    · have ih := mergeExtents_cost (l::ls) rs
      simp [mergeExtents,first,ih.1]
      simp only [List.length_cons] at ih
      omega
termination_by L.length+R.length

def Result.install (o : Result) : TimeM ℕ (List CutGuard) := do
  let fresh ← buildCuts o.newCuts
  mergeExtents o.saved fresh

theorem Result.install_cost (o : Result) :
    o.install.ret=o.index ∧ o.install.time≤9*o.saved.length+21*o.newCuts.length+2 := by
  obtain ⟨fresh,paid⟩ := buildCuts_cost o.newCuts
  obtain ⟨result,charge⟩ := mergeExtents_cost o.saved (o.newCuts.map CutGuard.fromVertices)
  simp only [install,TimeM.ret_bind,TimeM.time_bind,fresh,paid,result]
  rw [List.length_map] at charge
  exact ⟨rfl,by omega⟩

theorem count_chords (runs : List (ℝ×ℝ)) (vertices : List Point) :
    (MarkerGap.scan runs vertices).1.length≤runs.length := by
  induction runs generalizing vertices with
  | nil => simp [MarkerGap.scan]
  | cons pair tail ih =>
    obtain ⟨x,y⟩ := pair
    simp only [MarkerGap.scan,List.length_append,List.length_cons]
    rw [Nat.add_comm tail.length]
    exact Nat.add_le_add Option.length_toList_le (ih _)

end CreateShortcuts

end DCH.Merger
