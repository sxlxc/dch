module

public import DCH.Merger.CreateTapeCoverage
public import DCH.Merger.Machine.CreateTapeRedraw
import Mathlib.Tactic

/-! Pay for the labelled splice using the actual shortcut traversals and endpoint writes in the same execution. This avoids a second amortization of column visits. -/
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

variable {buf : Reestablish.Buffer} {rows : List MarkerRead.Row}

theorem pack_charge (links : CutGuard → ShortcutRuns.Links) (cs : List CutGuard) (ps : List Point) :
    6*ps.length≤(ShortcutRuns.pack links cs ps).time := by
  induction cs generalizing ps with
  | nil => simp [ShortcutRuns.pack];omega
  | cons g cs ih =>
    obtain ⟨a,b⟩ := readWhile_cost (fun p : Point => decide (p.1<g.lo)) ps
    obtain ⟨c,d⟩ := readWhile_cost (fun p : Point => decide (p.1≤g.hi)) (before g ps).rest
    change (before g ps).taken.length+(before g ps).rest.length=ps.length at a
    change (before g ps).visits=(before g ps).taken.length+1 at b
    change (through g ps).taken.length+(through g ps).rest.length=(before g ps).rest.length at c
    change (through g ps).visits=(through g ps).taken.length+1 at d
    have := ih (through g ps).rest
    simp only [ShortcutRuns.pack,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
    omega

theorem body_charge (cs : List CutGuard) (links : CutGuard → ShortcutRuns.Links)
    (rows : List MarkerRead.Row) (ps : List Point) :
    6*ps.length≤(body cs links rows ps).time := by
  have := pack_charge links cs ps
  simp only [CreateShortcuts.body,TimeM.time_bind]
  omega

def redrawAt (heap : Storage) (root : ℕ) (get : Point → EdgeNames)
    (a b : ℝ) (buf : Reestablish.Buffer) (edge : Fields) (fresh : List CutGuard) : TimeM ℕ Strip := do
  let cs ← CreateShortcuts.trace edge a (fromBuffer buf)
  redraw heap root get a b buf.middle cs fresh

theorem redraw_bill
    (cs : List CutGuard)
    (found : (CreateShortcuts.trace edge a (fromBuffer buf)).ret=cs)
    (made : (body cs (samples heap root get) rows buf.middle).ret.2=fresh)
    (cost : (redraw heap root get a b buf.middle cs fresh).time≤
      624*buf.middle.length+696*cs.length+392*fresh.length+60) :
    (redrawAt heap root get a b buf edge fresh).time≤
      104*(place a buf edge (samples heap root get) rows).time := by
  have bill := body_charge cs (samples heap root get) rows buf.middle
  simp only [redrawAt,place,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,found,made,
    patchLinks,paint_cost]
  omega

theorem patch_bill (job : Job) (edge current : Fields) (heap : Storage) (root : ℕ)
    (get : Point → EdgeNames)
    (cost : let p := (job.read edge (samples heap root get)).ret
            (redraw heap root get job.lo job.hi job.buf.middle p.old p.fresh).time≤
              624*job.buf.middle.length+696*p.old.length+392*p.fresh.length+60) :
    let p := job.read edge (samples heap root get)
    (redraw heap root get job.lo job.hi job.buf.middle p.ret.old p.ret.fresh).time≤
      104*(p.time+(p.ret.commit current).time) := by
  let links := samples heap root get
  let p := (job.read edge links).ret
  have billed := redraw_bill (edge:=edge) (a:=job.lo) (rows:=job.rows) (b:=job.hi) (buf:=job.buf)
    (fresh:=p.fresh) (heap:=heap) (root:=root) (get:=get) p.old
    (by simp [p,Job.read]) (by simp [p,Job.read,links]) cost
  simp only [redrawAt,TimeM.time_bind] at billed
  have read : (CreateShortcuts.trace edge job.lo (fromBuffer job.buf)).ret=p.old := by simp [p,Job.read]
  rw [read] at billed
  dsimp only
  rw [Job.read_cost]
  change _+(redraw heap root get job.lo job.hi job.buf.middle p.old p.fresh).time≤_ at billed
  change (redraw heap root get job.lo job.hi job.buf.middle p.old p.fresh).time≤_
  omega

end ClipAccess

end DCH.Merger.Physical.PaperReplace
