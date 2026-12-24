module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClearEnds
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Input
public import DCH.Unified.Merger.SpineFront.GuardHistory
import Mathlib.Tactic

/-! Discharge the forward sweep's conditions on the actual work witness.
The historical case needs tags even after a defining vertex has left the lane.
The scan can traverse consecutive clipped runs. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open DCH.JoinDelete.Physical (Directory)
variable {d : Directory} {k : ℕ} {x y : Data}

theorem spaced_of_chords (logical : Logical x I K u) (chords : ∀ i, Chords x i) :
    ∀ i, SpacedCuts x i I K := by
  intro i
  filter_upwards [logical.cert,TieBookWrapper.padded logical.legal K] with τ cert pad
  have dir := cert.directions i
  apply Separators.of_chords dir.apart
  intro k mk
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
  have vert {a : Loc} (m : a.point ∈ (x.lane i).map Loc.point) :
      a.eval τ ∈ upperVertices ((painted τ I K).side i).toFinset := by
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp m
    simpa only [Loc.eval,eq] using vertex_of_lane dir.bare pad.legal mv
  have left := vert (a:=c.left) (chords i c mc).1
  have right := vert (a:=c.right) (chords i c mc).2
  change c.symbolic.evalOption τ = some k at ev
  unfold SymbolicCreate.SymShortcut.evalOption at ev
  split at ev
  · cases Option.some.inj ev
    exact ⟨left,right⟩
  contradiction

def spaced : Invariant := ⟨fun x I K => certified.holds x I K ∧ ∀ i, SpacedCuts x i I K,
  fun logical chords fresh vacant nil clean firm => ⟨certified.start logical chords fresh vacant nil clean firm,spaced_of_chords logical chords⟩,ordinary⟩

def chorded : Invariant := ⟨fun x I K => Guarded x I K ∧ ∀ i, Chords x i,
  fun _ chords fresh _ _ _ _ => ⟨guarded_of_fresh fresh,chords⟩,ordinary⟩

open SpineFront (HistoricalTips historical_of_chords)

def historical : Invariant := ⟨fun x I K => Guarded x I K ∧ TaggedCuts x ∧ ∀ i, HistoricalTips x I K i,
  fun logical chords fresh _ _ _ _ =>
    ⟨guarded_of_fresh fresh,.of_chords logical chords,fun i => historical_of_chords (chords i)⟩,ordinary⟩

namespace TaggedCuts
variable (job : Work root I J K G u b flip p xs h f s out)
/-- The front edit preserves the original side of both defining points, even
when one of them has ceased to be a vertex. -/
theorem after_front (old : TaggedCuts job.x) : TaggedCuts job.data := by
  intro d c mc
  obtain ⟨a,ma,_,left,right⟩ := job.post.model.cuts _ _ mc
  rw [left,right]
  exact old d a (CutList.retained_mem.mp ma).1

end TaggedCuts

theorem historical_front (w : Work root I J K G u b flip p xs h f s out)
    (edit : PerturbedEdit I K b p xs J G flip) (old : historical.holds w.x I K) :
    TaggedCuts w.data ∧ ∀ d, HistoricalTips w.data J G d := by
  obtain ⟨_,_,post⟩ := w.post.slab
  exact ⟨TaggedCuts.after_front w old.2.1,fun d =>
    w.post.model.historical post edit (old.2.2 d)⟩

theorem conditions (w : Work root I J K G u b flip p xs h f s out)
    (ready : StrongReady spaced d root I K u k h) : Refinement.Conditions w := by
  obtain ⟨x,old,_,⟨tags,guards⟩,_⟩ := ready.layout
  have now := before_input w ready.rep
  exact ⟨keys w,guards old now,walls (TaggedCuts.transfer tags old now)⟩

theorem all_chords (w : Work root I J K G u b flip p xs h f s out)
    (ready : StrongReady chorded d root I K u k h) :
    ∀ i, Chords w.x i := by
  obtain ⟨x,old,_,_,chords⟩ := ready.layout
  have now := before_input w ready.rep
  intro i c mc
  obtain ⟨v,mv,l,r⟩ := old.cut_fields now mc
  rw [←l,←r,now.logical.sources,←old.logical.sources]
  exact chords i _ mv

theorem conditions_of_chords (w : Work root I J K G u b flip p xs h f s out)
    (ready : chorded.holds w.x I K) :
    Refinement.Conditions w ∧ Chords w.x (!b) ∧ ClearEnds w.data (!b) := by
  obtain ⟨guard,chords⟩ := ready
  exact ⟨⟨keys w,guard,walls (.of_chords (before w).logical chords)⟩,chords _,clear_of_chords (w:=w) (chords _)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
