module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateBufferIncidence
import Mathlib.Tactic

/-! Execute the marker scan and chord installation from the clipped cursor alone. The extent window is a postcondition, so the caller supplies no second cursor. -/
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

open ApplyShortcuts (facePoint extent_end Predecessor)
variable {old : List CutGuard} {g h : CutGuard} {p q : Point}
  {edge : Point → Option CutGuard} {buf : Reestablish.Buffer} {x : ℝ}

open MarkerRead (Row Reads walk)
variable {links : CutGuard → Links} {rows : List Row}

def body (gs : List CutGuard) (links : CutGuard → Links) (rows : List Row) (xs : List Point) :
    TimeM ℕ (Result × List CutGuard) := do
  let chunks ← pack links gs xs
  let (markers,runs) ← walk rows
  let out ← batch gs markers runs chunks
  TimeM.tick 12
  pure out

def onBuffer (a : ℝ) (buf : Reestablish.Buffer) (edge : Point → Option CutGuard)
    (links : CutGuard → Links) (rows : List Row) : TimeM ℕ (Result × List CutGuard) := do
  TimeM.tick (8*buf.work)
  let mid ← trace edge a (fromBuffer buf)
  body mid links rows buf.middle

def onCursor {chain : List Point} {x : ℝ} (a b : ℝ) (cur : Reestablish.Cursor chain x)
    (edge : Point → Option CutGuard) (links : CutGuard → Links) (rows : List Row) :=
  onBuffer a (cur.collect a b) edge links rows

theorem Window.compare (w : Window a b l mid r) (walk : BufferWalk T H a b buf)
    (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (inc : Incidences (l++mid++r) edge) (links : CutGuard → Links) (rows : List Row) :
    let call := onBuffer a buf edge links rows
    let full := sweep b (mid++r) links rows buf.middle
    call.ret=full.ret ∧ call.time≤8*buf.work+14*buf.middle.length+15+full.time := by
  obtain ⟨found,paid⟩ := w.inspect walk index sep inc
  have eq := (collect_correct (fun g m => (w.meets g m).1) w.after_).1
  simp only [onBuffer,sweep,body,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,found,eq]
  exact ⟨trivial,by omega⟩

theorem Window.on_cursor (w : Window a b l mid r) (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H (l++mid++r)) (table : JumpTable T (l++mid++r) links)
    (inc : Incidences (l++mid++r) edge)
    (read : Reads rows E gs) (cur : Reestablish.Cursor (UpperChain (discretize T H)) x)
    (inside : x∈Icc a b)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := onCursor a b cur edge links rows
    Renewed Z E gs l mid r out.ret ∧
    out.time≤704*openColumns (UpperChain (discretize T H)) a b+264*rows.length+1953 := by
  obtain ⟨correct,bill⟩ := w.execute_correct plan index table read cur inside active sep
  have count := (cursor_read cur inside).2.2.1
  obtain ⟨same,extra⟩ := w.compare (bufferWalk cur inside) index sep inc links rows
  simp only [execute,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick] at correct bill
  unfold onCursor
  exact ⟨same.symm ▸ correct,by omega⟩

theorem on_cursor_region {chain : List Point} (domain : chain=UpperChain (discretize T H))
    (plan : MarkerSchedule Z a b E gs)
    (index : Extents T H old) (table : JumpTable T old links) (inc : Incidences old edge)
    (read : Reads rows E gs) (cur : Reestablish.Cursor chain x) (inside : x∈Icc a b)
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let out := onCursor a b cur edge links rows
    (∃l mid r,old=l++mid++r ∧ Window a b l mid r ∧ Renewed Z E gs l mid r out.ret) ∧
    out.time≤704*openColumns chain a b+264*rows.length+1953 := by
  subst chain
  obtain ⟨l,mid,r,rfl,w⟩ := Window.split (a:=a) (b:=b) index.order
  obtain ⟨ok,work⟩ := w.on_cursor plan index table inc read cur inside active sep
  exact ⟨⟨l,mid,r,rfl,w,ok⟩,work⟩

end CreateShortcuts

end DCH.Merger
