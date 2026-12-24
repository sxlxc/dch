module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateExtentWindow
import Mathlib.Tactic

/-! Run the batch algorithm on the touched extent list. The comparison with a full scan is only used to transport the geometric proof. -/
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

theorem batch_cost (mid : List CutGuard) (ms : List Point) (runs : List (Point×Point))
    (blocks : List Block) (ord : Ordered mid) (inc : Increasing ms)
    (sort : (columns blocks).Pairwise (fun p q => p.1<q.1)) (small : (columns blocks).length≤3*blocks.length) :
    (batch mid ms runs blocks).time≤236*blocks.length+36*ms.length+80*runs.length+117*mid.length+57 := by
  let guard := ShortcutGuardScan.scan mid ms
  let free := ShortcutGuardScan.scan guard.hit (columns blocks)
  let xs := intervals runs
  let o := create mid ms (columns blocks) xs
  have sub : guard.hit.Sublist mid := (ShortcutGuardScan.spec mid ms ord inc).1
  have win : free.free.Sublist (columns blocks) :=
    (ShortcutGuardScan.spec guard.hit _ (ord.sublist sub) (sort.imp fun lt => lt.le)).2.1
  have l := ShortcutGuardScan.cost mid ms
  have r := ShortcutGuardScan.cost guard.hit (columns blocks)
  have f := MarkerGap.scan_linear xs free.free
  change guard.cost≤_ at l
  change free.cost≤_ at r
  have count : o.newCuts.length≤xs.length := count_chords xs _
  have merge := o.install_cost.2
  have len : xs.length=runs.length := List.length_map ..
  have size : o.saved.length≤mid.length := sub.length_le
  have low := sub.length_le
  have high := win.length_le
  simp only [batch,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick]
  change 20*blocks.length+5*runs.length+1+
    (18*(guard.cost+free.cost+(MarkerGap.scan xs free.free).2+1)+(o.install.time+0))≤_
  omega

theorem batch_data (mid : List CutGuard) (ms : List Point) (runs : List (Point×Point))
    (blocks : List Block) :
    let o := create mid ms (columns blocks) (intervals runs)
    (batch mid ms runs blocks).ret=(o,o.index) := by
  simp only [batch,TimeM.ret_bind,TimeM.ret_pure,Result.install_cost]

theorem Window.run (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (input : Input T H E gs (l++mid++r) ms blocks)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (separate : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := batch mid ms (pairs gs) blocks
    Installed Z E gs mid out.ret ∧
    out.time≤236*blocks.length+36*ms.length+80*gs.length+117*mid.length+57 := by
  have whole := (batch_correct plan input active separate).1
  have inc := input.sequence
  have order := input.index.order.sublist (sub ..)
  have within (p) (m : p∈ms) := plan.bounded p (input.marked ▸ List.mem_toFinset.mpr m)
  have saved := w.scan_saved input.index.order inc within
  obtain ⟨parts,fit,sorted,_⟩ := input.compressed
  have paid := batch_cost mid ms (pairs gs) blocks order inc (sorted.sublist fit.sublist) fit.length
  rw [pairs,List.length_map] at paid
  refine ⟨?_,paid⟩
  rw [batch_data] at whole ⊢
  let old := create (l++mid++r) ms (columns blocks) (intervals (pairs gs))
  let cut := create mid ms (columns blocks) (intervals (pairs gs))
  have keep : cut.saved=old.saved := saved
  have chords : cut.newCuts=old.newCuts := by
    simp only [cut,old,create,saved]
  have index : cut.index=old.index := by rw [Result.index,keep,chords,Result.index]
  have fam : cut.family=old.family := by rw [Result.family,keep,chords,Result.family]
  change Installed _ _ _ _ (old,old.index) at whole
  change Installed _ _ _ _ (cut,cut.index)
  obtain ⟨sub_,seen,built,order_⟩ := whole.origins
  change ∀k,_ ↔ ∃g∈old.saved,g.cut=k at seen
  change ∀k,k∈old.newCuts ↔ _ at built
  change old.newCuts.Pairwise _ at order_
  rw [←keep] at seen
  rw [←chords] at built order_
  refine ⟨fam.trans whole.geometry,?_,?_,?_,?_,?_,?_,seen,built,order_⟩
  · rw [show (cut,cut.index).1.family=old.family from fam];exact whole.active
  · rw [show (cut,cut.index).1.family=old.family from fam];exact whole.separate
  · rw [show (cut,cut.index).1.family=old.family from fam];exact whole.anchors
  · rw [show (cut,cut.index).1.family=old.family from fam];exact whole.spacing
  · change Extents T cut.family cut.index
    rw [fam,index]
    exact whole.index
  · exact (ShortcutGuardScan.spec mid ms order inc).1

end CreateShortcuts

end DCH.Merger
