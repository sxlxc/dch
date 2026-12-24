module
public import DCH.Unified.Merger.TwoPhaseEngine.EngineCounts
public import DCH.Unified.Merger.TwoPhaseEngine.RetainedFeed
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

def phaseTwoRoutine (b : Bool) : Refine.Code :=
  .seq (Refine.main (port 27)) (Second.Direction.stage b) refineCellRoutine

def Second.setup (len : ℕ) (ys : List SiteData) :=
  394*len + buildCost ys + Second.work ys.reverse + 32

/-- Fix the actual result of the packing pass. In particular its retained
headers cannot be replaced by other headers with the same addresses. -/
def Second.Constructed (x : Data) (b : Bool) (τ : Params) (base : Heap) (zs : List SiteData)
    (blocks : List (HeldSegment S L tab)) (start : State) (regs : Fin R_win → Word)
    (v : State) (ys : List SiteData) :=
  Second.Built b τ base zs blocks v ys ∧
    (∃ g, Retained base .nil g (saved v (cell 31)) zs.reverse ∧
      Pushed (!b) g .nil v.heap ys ∧ Second.Pinned.Located g (x.lane b) (x.lane (!b)) ys) ∧ ∃ a k,
    (Second.Direction.stage b).Runs (Refine.packed start (Second.scratch regs))
      (Refine.packed v a) k (start.size + capacity ys + C_col_space*(1+Second.width ys.reverse))

/-- The worklist reversal is physical. The proof uses the complete list
returned by the build and never resets the heap between candidates. -/
theorem phaseTwoFramed_runs (Q : Heap → Prop) (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    {start : State} {base : Heap} {rel : _ → SiteData → Prop} {zs : List SiteData}
    (stack : CoalescingStack (fun j band => Second.Pinned.Ready j base x (!b) τ band)
      base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse)
    (zero : saved start (arg 9) = .nil) (empty : saved start (cell 31) = .nil)
    (legal : J.Legal) {j : PointerBridgeSearch.Links} (path : Tagged base (x.lane b) j)
    (src : (x.lane b).map Loc.point = source J G b)
    (regs : Fin R_win → Word) (nil : regs (win 8) = .nil)
    (init : ∀ v ys, Second.Constructed x b τ base zs blocks start regs v ys →
      ∃ frame, Q frame ∧ ∃ P, Refine.Stable W x b τ frame limit P ∧ P v (Second.jobs blocks ys) [] fuel) :
    let input := Refine.packed start (Second.scratch regs)
    ∃ frame, Q frame ∧ ∃ t a ys edit es k ops, let out := Refine.packed t a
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
  intro input
  obtain ⟨v,d,g,ys,i,first,_,_,head,blank,zro,dir,kept,flags,held,rows,models,clean,dom,keepBank,found,pay⟩ :=
    Second.stackCandidates_runs chain stack zero empty legal path src regs nil
  have built : Second.Built b τ base zs blocks v ys :=
    ⟨head,blank,zro,⟨g,kept,held⟩,flags,rows,models,clean,dom⟩
  obtain ⟨frame,hq,P,ok,ready⟩ := init v ys ⟨built,⟨g,kept,held,found⟩,d.reg,i,first⟩
  obtain ⟨t,a,edit,es,k,ops,last,_,fixed,closed,forest,trace,fees,len,bound⟩ :=
    refineCell_runs ok ready d.reg
  obtain ⟨eq,count⟩ := Second.jobs_sites models
  rw [eq,Engine.reverse_reserve] at trace
  rw [count] at len
  obtain ⟨_,split,_⟩ := (ok.layout ready).1.1
  have keep := fixed (cell 32) (by decide)
  have savedFeed := Second.save_feed kept held split fixed closed
  have go := Routine.seq_runs (Refine.main (port 27)) first last
  refine ⟨frame,hq,t,a,ys,edit,es,_,ops,go,sweep_audit go,?_,keepBank.trans ?_,savedFeed,closed,models,forest,Second.segments models forest,
    by rw [forest.count,count],trace,fees,len,?_,?_⟩
  · rw [Second.Direction.bit,keep];exact dir
  · rintro j (rfl|rfl|rfl) <;> exact fixed _ (by decide)
  · exact ⟨i,by omega,pay,by omega⟩
  unfold Second.setup
  omega

end DCH.Unified.Merger.TwoPhaseEngine
