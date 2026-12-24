module

public import DCH.Merger.CreateTapeCoverage
public import DCH.Merger.Machine.CreateTapePaste
import Mathlib.Tactic

/-! Apply the labelled reconstruction to the reached forward scan. The patch has the exact old extent boundaries from the incidence walk, and its two exterior threads are shared. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open MarkerGap
open ShortcutGuardScan (Ordered CutHits)
variable {links : CutGuard → ShortcutRuns.Links} {fetch : CutGuard → Point → EdgeNames}

variable {S : Finset Point} {E : Finset Point} {Z : Set ℝ} {a b x : ℝ} {gs : List (MarkerGap S T H)}
  {l cs r fresh : List CutGuard} {o : CreateShortcuts.Result} {edge current : Fields}
  {job : Job} {patch : CutPatch} {N : Finset Shortcut}
open Tape

variable {rows : List MarkerRead.Row} {chain : List Point} {buf : Reestablish.Buffer}

def singleJob (a b : ℝ) (buf : Reestablish.Buffer) (rows : List MarkerRead.Row) : Job :=
  ⟨a,b,buf,rows⟩

theorem Reader.front (data : Reader xs heap root T H old get)
    (cur : Reestablish.Cursor chain x) (chain_ : chain=UpperChain (discretize T H))
    (pos : x∈Icc a b) (plan : MarkerSchedule Z a b E gs)
    (inc : Incidences old edge) (cover : CoversCuts T H a b Z)
    (low : Protected T H E a) (high : Protected T H E b)
    (done : Placed Z E gs a b old l cs r
      (place a (cur.collect a b) edge (samples heap root get) rows).ret) :
    let buf := cur.collect a b
    let cuts := place a buf edge (samples heap root get) rows
    let out := redrawAt heap root get a b buf edge cuts.ret.1.2
    (∃after,Pasted xs T H (wings l r ∪ cuts.ret.1.1.family) get after [singleJob a b buf rows] [out.ret]) ∧
      out.time≤104*cuts.time := by
  subst chain
  have idx := data.index
  rw [done.split] at idx inc
  let buf := cur.collect a b
  let links := samples heap root get
  let cuts := place a buf edge links rows
  have found : (CreateShortcuts.trace edge a (fromBuffer buf)).ret=cs :=
    (done.window.inspect (bufferWalk cur pos) idx idx.separate inc).1
  have result : Renewed Z E gs l cs r (cuts.ret.1.1,cuts.ret.1.2) := done.installed
  obtain ⟨written,cost⟩ := data.redraw result plan done.window done.split cover cur pos
  have same : (body cs links rows buf.middle).ret.2=cuts.ret.1.2 := by
    simp only [cuts,place,TimeM.ret_bind,TimeM.ret_pure,found]
  have work := redraw_bill (rows:=rows) cs found same cost
  have changes_ := result.changes done.window plan idx low high
  let j := singleJob a b buf rows
  have off (x) (h : OffJobs [j] x) := changes_.agree (h j List.mem_cons_self)
  have order : OrderedJobs [j] := by simp [OrderedJobs]
  refine ⟨?_,work⟩
  apply WrittenAll.paste _ order off data.names
  simp only [redrawAt,TimeM.ret_bind]
  change WrittenAll xs T _ _ [ (ClipAccess.redraw heap root get a b buf.middle
    (CreateShortcuts.trace edge a (fromBuffer buf)).ret cuts.ret.1.2).ret ]
  rw [found]
  exact .cons written .nil

end ClipAccess

end DCH.Merger.Physical.PaperReplace
