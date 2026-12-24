module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecEngage
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecController
import Mathlib.Tactic

/-! Charge only the actual clipped queries issued while the temporary bridge rows are installed. -/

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
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {win : Hull.Window} {ll rr : Option Refit}

open TieBookWrapper (values delivered)
variable {u' : Name} {edgeList : List Hull.Edge}

open TwoPhaseEngine
variable {q : Heap}

variable {patched : Heap} {jump : Bypasses}


variable {old : Data} {words regs : Fin 32 → Word}

variable (w : Departed root I J K G u b p pkt h g f s t x y a lo hi vs done_ words)

variable {P : Invariant} {cap : ℕ}

def armed := Routine.seq (initial 19) depart
  (.seq (initial 19) cycle (tieAll.bank 32))

structure Meter (x y : Data) (J : Inputs) (G : Finset Point) (lo v hi : Loc)
    (k₁ k₂ : ℕ) : Prop where
  observed : ∃ words old patched jump reg, Cost.Recorded words x lo v hi ∧
    (∀ d, Tagged old (y.lane d) (y.jump d)) ∧
    Installed y J G words old patched jump ∧
    Saved x (temp y jump) J G v false reg k₁ (Measured patched J.points) ∧
    Saved x (temp y jump) J G v true reg k₂ (Measured patched J.points)

def Activated : Prop :=
  ∀ {root I J K G u b p pkt h g f s t x y a lo hi vs done_ words},
    Departed root I J K G u b p pkt h g f s t x y a lo hi vs done_ words →
    ∃ patched jump, Installed y J G words t.heap patched jump

def Charging (P : Invariant) (cap : ℕ) : Prop :=
  ∀ {D root I K u k h J G b p pkt g f x y a lo hi vs done_ k₁ k₂ ll rr win} {s t : Whole},
    FundedAt P D root I K u k h x →
    Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win →
    EmptyIndex y → Meter x y J G lo a.pivot hi k₁ k₂ →
    Invoice P cap D root I J K G u p pkt x y done_ k₁ k₂ ll rr win

theorem Departed.tagged (w : Departed root I J K G u b p pkt h g f s t x y a lo hi vs done_ words) :
    ∀ d, Tagged t.heap (y.lane d) (y.jump d) := by
  obtain ⟨_,_,_,_,phase,_⟩ := w.prior
  intro d
  apply (w.ready.guard.1 d).move
  intro v m
  obtain ⟨_,rd,_⟩ := node_live (w.ready.guard.1 d) m
  exact (phase.split.read rd).trans rd.symm

theorem armed_runs (active : Activated) (priced : Charging P cap)
    (empty : ∀ {x I K}, P.holds x I K → EmptyIndex x) :
    Prepaid P cap armed := by
  intro D root I K u k h J G b p pkt g f x a lo hi s regs funds inside sp ptr top input
  obtain ⟨t,words,y,vs,done_,prep,state⟩ := inside.depart_runs
    (empty funds.extra) sp ptr top input regs
  obtain ⟨patched,jump,installed⟩ := active state
  obtain ⟨z,k₁,k₂,search,receipt,left,right⟩ := state.cycle_runs installed
  obtain ⟨v,ll,rr,win,run,repaired⟩ := receipt.tieAll_runs
  have commit := tieAll.bank_runs words run
  have go := Routine.seq_runs (initial 19) prep (Routine.seq_runs (initial 19) search commit)
  obtain ⟨_,_,_,_,phase,_⟩ := state.prior
  have size : t.size+4 = s.size+4*pkt.length := phase.size
  have upper := search.output_size
  change z.size ≤ t.size+3 at upper
  exact ⟨v,words,y,vs,done_,k₁,k₂,ll,rr,win,go.mono (by omega) (by omega),repaired,state.empty,
    priced funds repaired state.empty ⟨words,t.heap,patched,jump,extraView z,state.recorded,
      state.tagged,installed,left,right⟩⟩

theorem deep (restore : Reconstruction P) (active : Activated) (priced : Charging P cap)
    (empty : ∀ {x I K}, P.holds x I K → EmptyIndex x) :
    EditRuns P true controller_room (price cap) (process armed) :=
  controller restore (armed_runs active priced empty)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
