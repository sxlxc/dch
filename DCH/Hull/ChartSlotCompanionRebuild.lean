module

public import DCH.Hull.ChartSlotCompanionSite
import Mathlib.Tactic

/-! Run the chart handoff, physical release, recursive transfers and extractor publication in one execution. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

def rebuild (Q : Routine 16 9) : Routine 16 9 := .seq 0 stage (operation Q)

def before_ (a : Tree) (cache : Paper.Cache) (table : Merger.LocatorTable) : Tree :=
  ⟨.fork a.tree (.leaf []) cache table,a.mergerTime,a.mergerUnits⟩

def charge (a b : Tree) := 7*(UpperChain a.store).length+15+
  (ForkPath.clock b-ForkPath.clock a)

structure Repaired (rep : Rows 9 → Tree → Prop) (m : ExtractorMove.Mem) (pivot : Cell)
    (send : Bool) (ps : List Point) (step : PhysicalStep Paper.Cache)
    (a : Tree) (cache : Paper.Cache) (table : Merger.LocatorTable) (f : Form)
    (n : ExtractorMove.Mem) (b : Tree) : Prop where
  paid : ForkPath.clock a≤ForkPath.clock b
  checked : CheckRun publicOps (.branch true f .leaf) step (before_ a cache table) b
  rebuilt : Rebuilt (Placed d q.fork.upper leaf) publicOps d
    (q.Framed rep m pivot send ps) a [] root leaf q.fork.upper n.heap b
  origin : Origin d root leaf q.fork.upper (q.Framed rep m pivot send ps) n.heap b
  packet : send=true → Packet d n.heap ps (n.reg 0)
  slot : n.reg 2=.ptr pivot.addr
  returned : Detached d n.heap pivot.point pivot.addr
  parent : n.reg 12=.ptr root

theorem rebuild_runs (entry : q.Entered rep m pivot send ps a)
    (recurse : q.Recurse rep m pivot send ps Q step live budget)
    (cache : Paper.Cache) (table : Merger.LocatorTable) (f : Form) :
    ∃n b,(rebuild Q).Runs m n (charge a b) (m.size+budget+extra (S∪T)) ∧
      q.Repaired rep m pivot send ps step a cache table f n b := by
  have paid : (q.staged m).size≤m.size+budget+extra (S∪T) := by rw [q.stage_size];omega
  obtain ⟨n,b,run,mon,verified,rebuilt,source,news,slot,ret,par⟩ :=
    run_origin (q.site entry recurse) cache table f ((q.stage_arg _).trans entry.arg)
      paid (by simpa only [entry.points,List.toFinset_nil] using q.staged_counts entry.extends_)
      (by simp) (by simp) (by simpa only [entry.points,List.toFinset_nil,initial_need] using entry.live_)
      (by simpa [entry.points] using entry.absent)
  refine ⟨n,b,(Routine.seq_runs 0 (q.stage_runs entry.extends_ entry.arg) run).mono ?_ (by omega),
    mon,verified,rebuilt,source,news,slot,ret,par⟩
  change 7*(UpperChain (S∪T)).length+14+1+(ForkPath.clock b-ForkPath.clock a)≤charge a b
  simp [charge,entry.points]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
