module

public import DCH.Merger.CreateTapeCoverage
public import DCH.Merger.Machine.CreateTapeWalk
import Mathlib.Tactic

/-! Reconstruct a clipped thread interval from a buffered job and its corresponding cut patch. Charge for the sampled addresses, all new rows and labels, retiring replaced rows and linking the two boundaries. -/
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

structure Strip where
  rows : List Point
  tags : List EdgeNames

def redraw (heap : Storage) (root : ℕ) (get : Point → EdgeNames)
    (a b : ℝ) (ps : List Point) (cs fresh : List CutGuard) : TimeM ℕ Strip := do
  TimeM.tick (64*cs.length+1)
  let blocks ← ShortcutRuns.pack (samples heap root get) cs ps
  let rows ← build a b blocks fresh
  let tagged ← transfer get (sampleName heap root get) ps cs rows
  TimeM.tick (16*ps.length+32*rows.length+42)
  pure ⟨rows,tagged⟩

structure Written (xs : List Cell) (T : Finset Point) (N : Finset Shortcut) (a b : ℝ) (strip : Strip) : Prop where
  exactRows : strip.rows=interiorRows a b (UpperChain (discretize T N))
  labelled : List.Forall₂ (NamesAt xs) strip.rows strip.tags

theorem redraw_correct (result : Renewed Z E gs l cs r (o,fresh)) (plan : MarkerSchedule Z a b E gs)
    (w : CreateShortcuts.Window a b l cs r) (index : Extents T H (l++cs++r))
    (cover : CoversCuts T H a b Z)
    (table : JumpTable T (l++cs++r) (samples heap root get))
    (read : ∀g∈l++cs++r,∀p∈(samples heap root get g).samples,NamesAt xs p (sampleName heap root get g p))
    (ord : Sorted ps) (scan : Scanned T H a b ps) (names : ∀p∈ps,NamesAt xs p (get p)) :
    let out := redraw heap root get a b ps cs fresh
    Written xs T (wings l r ∪ o.family) a b out.ret ∧
    out.ret.rows.length≤3*(ps.length+cs.length)+2*fresh.length ∧
    out.time≤624*ps.length+696*cs.length+392*fresh.length+60 := by
  let jump_ := samples heap root get
  let packed := ShortcutRuns.pack jump_ cs ps
  let made := build a b packed.ret fresh
  let K := wings l r ∪ o.family
  have parts := w.samples index table ord (fun _ h => scan _ (Ioo_subset_Ioc_self h))
  obtain ⟨same,count,charge⟩ := result.built plan w index index.separate cover parts
  change made.ret=interiorRows a b (UpperChain (discretize T K)) at same
  change made.ret.length≤3*packed.ret.length+2*fresh.length at count
  change made.time≤152*packed.ret.length+104*fresh.length+14 at charge
  have sort : Sorted made.ret := same.symm ▸ (show Sorted (interiorRows a b (UpperChain (discretize T K))) from
    (upperChain_increasing _).filter _)
  have sub := Window.sub l cs r
  have supply : Supplied xs get jump_ (sampleName heap root get) ps cs made.ret := by
    refine ⟨ord,index.order.sublist sub,names,?_,?_⟩
    · intro g mg u mu
      refine ⟨?_,read _ (sub.subset mg) u mu⟩
      rw [show (jump_ g).samples=compress (run T g) from
        ShortcutRuns.Links.correct (table _ (sub.subset mg)) (sorted_run ..)] at mu
      exact (in_run.mp ((compress_sublist _).subset mu)).2
    · intro u mu
      rw [same,interiorRows,List.mem_filter,decide_eq_true_iff,mem_upperChain,upperVertices,discretize_exact] at mu
      exact result.origin plan w index index.separate cover table ord scan mu.2 mu.1
  obtain ⟨paid,sz⟩ := pack_cost jump_ cs ps
  have cost := transfer_cost get (sampleName heap root get) ps cs made.ret
  simp only [redraw,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure]
  change packed.time≤_ at paid
  change packed.ret.length≤_ at sz
  refine ⟨⟨same,supply.transfer sort⟩,?_,?_⟩
  · change made.ret.length≤_
    omega
  · change 64*cs.length+1+(packed.time+(made.time+((transfer get (sampleName heap root get) ps cs made.ret).time+
      (16*ps.length+32*made.ret.length+42+0))))≤_
    omega

end ClipAccess

end DCH.Merger.Physical.PaperReplace
