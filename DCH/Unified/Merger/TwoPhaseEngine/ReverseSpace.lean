module
public import DCH.Unified.Merger.TwoPhaseEngine.JobGrowth
public import DCH.Unified.Merger.TwoPhaseEngine.FrontProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase ColumnRay MergerBands MergerCharges
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine ArchiveWindow SplitterFast
open scoped Classical

variable {S T : Finset Point} {L H : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {b : Bool} {τ : Params} {base f : Heap} {x : Data}
  {ys zs : List SiteData} {start v : State} {regs : Fin R_win → Word}
  {raw : List (SiteBand S T H)} {j : Refine.Job T S L} {js : List (Refine.Job T S L)}
  {size : ℕ} {mode : BandJob → HeldSegment S L tab → Prop}
  {rel : SiteBand S T H → SiteData → Prop}

/-- The storage bound is paid once for the entire worklist, including
the eventual extra headers and overlapping entries of both child slices. -/
def slotBound (size count : ℕ) := 5 * (size + 2) + 3 * count

theorem Constructed.space (built : Constructed x b τ base zs blocks start regs v ys)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (d : Repaired raw) (p : d.Packet size)
    (stack : CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse) :
    Refine.Space (slotBound size blocks.length) (jobs blocks ys) [] := by
  have models := built.1.models
  have pending := built.pending chain (d.widths stack)
  constructor
  · have len := (d.source_size p stack models).1
    have bound := pending_probes pending
    obtain ⟨eq,count⟩ := jobs_sites models
    rw [eq,List.map_reverse,List.sum_reverse,count] at bound
    rw [occupancy,eq,List.append_nil,DisjointCore.slots,List.length_reverse,List.map_reverse,
      List.sum_reverse,←models.length_eq]
    unfold slotBound
    omega
  intro j m
  obtain ⟨_,_,_,rfl,model⟩ := from_jobs models m
  exact storage_closed ⟨_,model.2.2.2.2.2⟩

end DCH.Unified.Merger.TwoPhaseEngine.Second
