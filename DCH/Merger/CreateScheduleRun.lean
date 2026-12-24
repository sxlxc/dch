module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.MarkerScheduleSpacing
public import DCH.Merger.CreateExtentMerge
import Mathlib.Tactic

/-! Execute Create Shortcuts on a sequence of gaps that may skip whole streaks of the other polarity. The code receives point pairs, plus at most three representative vertices for each hidden block. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts

/-- Includes the block and endpoint traversals. Each charged scan visit
covers the point comparisons, a constant number of pointer operations
and allocation of its output cells. Chord installation is separate. -/
def batch (old : List CutGuard) (markers : List Point) (runs : List (Point×Point))
    (blocks : List Block) : TimeM ℕ (Result × List CutGuard) := do
  TimeM.tick (20*blocks.length+5*runs.length+1)
  let o := create old markers (columns blocks) (intervals runs)
  TimeM.tick (18*o.cost)
  let index ← o.install
  pure (o,index)

def pairs (gs : List (MarkerGap S T H)) := gs.map (fun m => (m.lo,m.hi))
variable {old : List CutGuard} {blocks : List Block} {markers : List Point}

structure Input (T : Finset Point) (H : Finset Shortcut) (E : Finset Point)
    (gs : List (MarkerGap S T H)) (old : List CutGuard) (markers : List Point) (blocks : List Block) : Prop where
  index : Extents T H old
  sequence : ShortcutGuardScan.Increasing markers
  marked : markers.toFinset=E
  compressed : ∃parts,Fits old blocks parts ∧ (data parts).Pairwise (fun p q => p.1<q.1) ∧
    ∀m∈gs,∀p,p.1∈m.slab → (p∈data parts ↔ p∈upperVertices T)

structure Installed (Z : Set ℝ) (E : Finset Point) (gs : List (MarkerGap S T H))
    (old : List CutGuard) (out : Result × List CutGuard) : Prop where
  geometry : out.1.family=renewed gs.toFinset E
  active : ∀k∈out.1.family,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)
  separate : (out.1.family : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))
  anchors : ∀p∈E,p∈frontier (clippedRegion (upperClosure T) H) →
    p∈frontier (clippedRegion (upperClosure T) out.1.family)
  spacing : SpliceView.SpacedOn T out.1.family E Z
  index : Extents T out.1.family out.2
  origins : Sources out.1 old gs E

theorem batch_correct (plan : MarkerSchedule Z a b E gs)
    (input : Input T H E gs old markers blocks)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (separate : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := batch old markers (pairs gs) blocks
    Installed Z E gs old out.ret ∧
    out.time≤236*blocks.length+36*markers.length+80*gs.length+117*old.length+57 := by
  obtain ⟨stored,sequence,rfl,parts,compressed,sorted,window⟩ := input
  have outside (m) (mm : m∈gs) (p) (pm : p∈markers) :=
    plan.clear _ mm p (List.mem_toFinset.mpr pm)
  have ends (m) (mm : m∈gs) := And.intro (List.mem_toFinset.mp (plan.ends _ mm).1)
    (List.mem_toFinset.mp (plan.ends _ mm).2)
  have scans (g) (mem : g∈gs) := (compressed.runs stored markers g (ends g mem)).cut.trans
    (congrArg cutRun (eligible_window g _ _ sorted (window g mem)))
  obtain ⟨equiv,local_,disj,front,_,cost,channels⟩ :=
    create_by_runs old markers (columns blocks) gs stored sequence (sorted.sublist compressed.sublist)
      plan.sorted (fun m mm => (plan.width _ mm).le) scans active separate outside
  let intervals_ := gs.map (fun m => (m.lo.1,m.hi.1))
  let o := create old markers (columns blocks) intervals_
  have count : o.newCuts.length≤gs.length :=
    (count_chords intervals_ _).trans (by simp [intervals_])
  obtain ⟨installed,merge⟩ := o.install_cost
  change o.cost≤_ at cost
  have size : o.saved.length≤old.length := channels.sub.length_le
  have len := compressed.length
  have spacing := plan.spacing (equiv ▸ disj)
  have same : intervals (pairs gs)=intervals_ := by simp [intervals_,intervals,pairs,List.map_map,Function.comp_def]
  simp only [batch,TimeM.ret_bind,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick,TimeM.ret_pure,same]
  refine ⟨⟨equiv,local_,disj,front,?_,?_,channels⟩,?_⟩
  · rw [equiv];exact spacing
  · rw [installed]
    exact channels.index stored plan.clear
  · change 20*blocks.length+5*(pairs gs).length+1+(18*o.cost+(o.install.time+0))≤_
    rw [pairs,List.length_map]
    omega

end CreateShortcuts

end DCH.Merger
