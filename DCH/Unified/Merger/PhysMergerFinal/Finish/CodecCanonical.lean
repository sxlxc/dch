module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecResident
import Mathlib.Tactic

/-! Choose the logical preimage of the compressed heap with the original shortcut pointers at deep vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)

def Canonical (y : Data) (q : Heap) := ∀ d, FullLanes q d (y.lane d)

theorem canonical_of_stable (h₀ : Canonical y current)
    (same : ∀ i ∈ laneIds y, q.lookup i = current.lookup i) : Canonical y q := by
  intro d
  refine ⟨(h₀ d).unique,?_⟩
  intro i hi
  have pos := inAll (List.getElem_mem hi)
  dsimp only
  rw [same _ (loc_key pos),same _ (cache_key pos)]
  exact (h₀ d).cells i hi

include w
theorem Repaired.canonical (D : Directory) :
    ∃ q u' stream, Candidate D root I J K G u u' p x y done_ q ll rr win stream ∧
      Canonical y q := by
  obtain ⟨_,u',stream,_,names,keep,rim,chords,rootAt⟩ := w.candidate D
  obtain ⟨_,phase,left,right⟩ := w.prior
  obtain ⟨q,masked,lane,_⟩ := phase.ready.logical
  refine ⟨_,u',stream,⟨dressed_mask ll rr masked,names,keep,rim,chords,rootAt⟩,
    canonical_of_stable lane ?_⟩
  obtain ⟨tab,_,stk⟩ := w.stock
  intro i m
  have no := stk.non_owner (.inr m)
  have off : ∀ v ∈ y.all, i ≠ (tab v).addr := by
    intro v mv e
    apply stk.off_index (ll:=ll) (rr:=rr) (stream:=stream) mv
    rw [←e]
    exact Stock.in_lane m
  rw [dressed,stk.away_plan right off no,stk.away_plan left off no]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
