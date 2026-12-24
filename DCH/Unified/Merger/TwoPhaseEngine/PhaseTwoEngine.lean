module
public import DCH.Unified.Merger.TwoPhaseEngine.FramedEngine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion TaggedLane MergerCharges
variable {S T U : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {raw : List (SiteBand S T H)}
  {x : Data} {J : Inputs} {G : Finset Point} {τ : Params} {b : Bool}
  {W : EdgeWindows T U} {frame : Heap} {limit fuel : ℕ}

/-- The worklist reversal is physical. The proof uses the complete list
returned by the build and never resets the heap between candidates. -/
theorem phaseTwoEngine_runs (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    {start : State} {base : Heap} {rel : _ → SiteData → Prop} {zs : List SiteData}
    (stack : CoalescingStack (fun j band => Second.Pinned.Ready j base x (!b) τ band)
      base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse)
    (zero : saved start (arg 9) = .nil) (empty : saved start (cell 31) = .nil)
    (legal : J.Legal) {j : PointerBridgeSearch.Links} (path : Tagged base (x.lane b) j)
    (src : (x.lane b).map Loc.point = source J G b)
    (regs : Fin R_win → Word) (nil : regs (win 8) = .nil)
    (init : ∀ v ys, Second.Constructed x b τ base zs blocks start regs v ys →
      ∃ P, Refine.Stable W x b τ frame limit P ∧ P v (Second.jobs blocks ys) [] fuel) :
    let input := Refine.packed start (Second.scratch regs)
    ∃ t a ys edit es k ops, let out := Refine.packed t a
      let peak := max (start.size + capacity ys + C_col_space*(1+Second.width ys.reverse)) limit
      (phaseTwoRoutine b).Runs input out k peak ∧ SweepAudit (phaseTwoRoutine b) input out k peak ∧
      Second.Direction.bit t = Second.Direction.first (ArchiveWindow.interiorBands raw) (Second.Direction.bit start) ∧
      Second.Direction.Keeps start t ∧ Second.SavedFeed frame t zs.reverse ∧ ClosedFeed frame t edit ∧ blocks.Forall₂ (CandidateModels (!b) τ) ys ∧
      Refine.Forest W τ (Second.jobs blocks ys) edit es ∧
      Second.Segments τ U blocks edit ∧ edit.length = blocks.length + es.length ∧
      TreeBill.Trace (archiveReserve ys) (archiveReserve edit) ops ∧
      (∀ op ∈ ops, op.2 = Refine.opFee) ∧ ops.length = blocks.length + 2*es.length ∧
      (∃ build ≤ k, build + archiveReserve ys ≤ Second.setup raw.length ys ∧
        k - build ≤ (ops.map Prod.fst).sum + Refine.fixedCost*ops.length + C_slice*fuel + 2) ∧
      k + archiveReserve ys ≤ (ops.map Prod.fst).sum + Refine.fixedCost*ops.length +
        C_slice*fuel + Second.setup raw.length ys + 2 := by
  obtain ⟨_,rfl,run⟩ := phaseTwoFramed_runs (W:=W) (fuel:=fuel) (limit:=limit) (· = frame)
    chain stack zero empty legal path src regs nil (fun v ys built => ⟨frame,rfl,init v ys built⟩)
  exact run

end DCH.Unified.Merger.TwoPhaseEngine
