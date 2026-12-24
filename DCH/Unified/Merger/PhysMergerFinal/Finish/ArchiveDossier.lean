module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchivePrevious
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookForecast
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open TwoPhaseEngine DisjointCoreTwoPhase
open Refine Overlay CertRefine PhysMergerStep
open Exchange Historical
namespace ArchiveNames
variable {x : Data} {b : Bool} {τ : Params} {S T : Finset Point}
  {H : Finset Shortcut} {tab : CandidateTable S} {r : Exchange.Record tab T H}
  {z : SiteData} {u v : Loc} {l : Line} {e : BoundRec} {vs : List Loc}


open DisjointCoreCreate (Boundaries CleanBound)
variable {I J : Inputs} {K : Finset Point}

theorem names (chain : ChainAt (x.lane b) τ S) (row : History.Corresponds τ r z)
    (src : Referenced x b z) (no : z.owner = none) : Indexing.Names x b z := by
  have atEnd {e : BoundRec} (a : EndAt x b e) : e.vertex ∈ x.lane b :=
    a.elim (fun m => m.1) (fun m => m.2.1.1)
  refine ⟨?_,(pointers src no).edge,?_,fun ne => (ne no).elim,fun _ => span chain row src⟩
  · intro hi
    cases hi
    · exact Indexing.in_all (atEnd src.lo)
    exact Indexing.in_all (atEnd src.hi)
  intro hi
  have exists_line {e : BoundRec} (_a : EndAt x b e) {p : SiteEnd S T H} {d : Bool}
      (m : e.matches τ d p) (k : e.kind = .established) :
      ∃ l ∈ e.line, l.hitB.isSome → l.hitA.isSome := by
    cases p with
    | equality => exact Kind.noConfusion (k.symm.trans m.1)
    | selected =>
      obtain ⟨_,_,l,ml,_,_,v,mv,_⟩ := m
      exact ⟨l,ml,fun _ => Option.isSome_iff_exists.mpr ⟨v,mv⟩⟩
  cases hi
  · exact exists_line src.lo row.low
  exact exists_line src.hi row.high

def Ordinary (x : Data) :=
  ∀ d, ∀ z ∈ x.archive d, z.owner = none → Referenced x d z

def Crossings (x : Data) :=
  ∀ d, ∀ z ∈ x.archive d, z.owner ≠ none →
    Indexing.Pointers x z ∧ ∀ e ∈ [z.lo,z.hi], e.kind = .equality ∧ CleanBound (x.lane (!d)) e

theorem ordinary_names (sources : Ordinary x) (legal : J.Legal)
    (aligned : ∀ d, (x.lane d).map (Loc.eval τ) = J.side d)
    (tiles : ArchiveBound.Tilings x J τ)
    (m : z ∈ x.archive b) (plain : z.owner = none) : Indexing.Names x b z := by
  have mb : z ∈ History.plain x b := List.mem_filter.mpr ⟨Data.mem_serial.mpr m,by simp [plain]⟩
  obtain ⟨_,_,rows⟩ := History.realize (tiles b) (legal.side_canonical (!b))
  obtain ⟨_,_,row⟩ := SpineCore.Seek.row_of rows mb
  have chain : ChainAt (x.lane b) τ (J.side b).toFinset :=
    ⟨(aligned b).trans (legal.side_canonical b),by rw [aligned]⟩
  exact names chain row (sources b z m plain) plain

theorem all_bounds (src : Ordinary x) (cross : Crossings x) :
    (∀ z ∈ x.both, Indexing.Pointers x z) ∧ Boundaries x ∧
    ∀ d, Indexing.Covered x d (x.archive (!d)) := by
  refine ⟨?_,?_,?_⟩
  · intro z m
    obtain ⟨d,md⟩ : ∃ d, z ∈ x.archive d :=
      (List.mem_append.mp m).elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)
    by_cases e : z.owner = none
    · exact pointers (src d z md e) e
    exact (cross d z md e).1
  · intro d z mz e me
    by_cases n : z.owner = none
    · rcases List.mem_cons.mp me with rfl|m
      · exact clean (src d z mz n).lo
      rw [List.mem_singleton.mp m]
      exact clean (src d z mz n).hi
    exact ((cross d z mz n).2 _ me).2
  intro d z mz e me hit
  by_cases n : z.owner = none
  · have row := src _ _ mz n
    have good : EndAt x (!d) e := by
      rcases List.mem_cons.mp me with rfl|m
      · exact row.lo
      rw [List.mem_singleton.mp m]
      exact row.hi
    simpa only [Bool.not_not] using target good hit
  exact Kind.noConfusion (((cross _ _ mz n).2 _ me).1.symm.trans hit.1)

end ArchiveNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
