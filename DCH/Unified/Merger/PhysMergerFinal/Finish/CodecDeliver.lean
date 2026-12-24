module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecHullRoute
import Mathlib.Tactic

/-! Wire the preserved old hull window into the indexed walk, sew the new interval and return the report. -/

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

def walkSource : Fin 16 → FrontWire.Source WWhole :=
  ![.copy (front 6),.clear,.copy (front 7),.clear,.clear,.clear,.clear,.clear,
    .clear,.clear,.clear,.clear,.clear,.clear,.clear,.clear]

def emitSource : Fin 16 → FrontWire.Source WWhole :=
  ![.clear,.copy (front 6),.copy (front 7),.copy (front 8),.clear,.clear,.clear,.clear,
    .clear,.copy (front 9),.clear,.clear,.clear,.clear,.clear,.clear]

theorem hullLoad (held : ports t win) :
    FrontWire.Load t (FrontWire.pair walkSource emitSource) (hullArgs win []) := by
  refine FrontWire.Load.pair ?_ ?_ ∅
  · intro i
    fin_cases i <;> first | rfl | exact held.1.symm | exact held.2.1.symm
  intro i
  fin_cases i <;> first | rfl | exact held.1.symm | exact held.2.1.symm
                        | exact held.2.2.1.symm | exact held.2.2.2.symm

abbrev WDeliver := WWhole + 32
abbrev DeliveryMem := Store WDeliver 10
abbrev initial (i : Fin 140) := Fin.castAdd 32 (front i)
abbrev answerSlot := Banks.right WWhole 32 (Banks.right 16 16 0)

def deliver : Routine WDeliver 10 :=
  .seq (initial 19) (FrontWire.fill (FrontWire.pair walkSource emitSource))
    (.seq (initial 19) (RegisterMap.program (IndexedHull.program false) (Banks.right WWhole 32))
      (rCopy answerSlot (initial 0)))

def finalHeap (win : Hull.Window) (D : Directory) (I J : Inputs)
    (G : Finset Point) (u' : Name) (p : Point) (h : Heap) :=
  win.heap (values D J G u') (delivered I J p) h

theorem Repaired.deliver_runs
    (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)
    (mask : Compressed y q (dressed ll rr done_)) (route : Route y win D I J G p u' q)
    (regs : Fin 32 → Word) :
    ∃ v core, deliver.Runs (t.extend regs) v (46*(delivered I J p).length+101)
          (t.size+(delivered I J p).length) ∧ v.reg (initial 9) = .ptr root ∧
      SpineBack.Output false D I J G p u' v.heap core f (v.reg (initial 0)) ∧
      Compressed y (finalHeap win D I J G u' p q) core := by
  obtain ⟨z,run,_,out,_⟩ := IndexedHull.program_runs (w.input mask route)
  have first := FrontWire.fill_runs (hullLoad w.held) regs
  have go := Banks.right_runs (a:=t.reg) run
  let m := Banks.store t.reg z.reg z.heap
  have last := rCopy_runs m answerSlot (initial 0)
  have size : m.size ≤ t.size + (delivered I J p).length := run.output_size
  have copy : m.reg answerSlot = z.reg (Banks.right 16 16 0) := Banks.right_reg ..
  have top : m.reg (initial 9) = .ptr root := (Banks.left_reg ..).trans
    (w.held.2.2.2.trans (congrArg Word.ptr w.window.rootAt))
  refine ⟨_,_,(Routine.seq_runs _ first (Routine.seq_runs _ go last)).mono ?_ ?_,?_,?_,
    packWindow mask _ _ _⟩
  · simp only [List.length_nil];omega
  · change max t.size (max (t.size + _) m.size) ≤ _
    omega
  · simpa [Store.put,show initial 9 ≠ initial 0 by decide] using top
  simp only [Store.put,Function.update_self,copy]
  exact out

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
