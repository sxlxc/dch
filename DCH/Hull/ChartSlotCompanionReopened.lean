module

public import DCH.Hull.ChartSlotCompanionRevisit
public import DCH.Hull.ChartSlotCompanionContinue
import Mathlib.Tactic

/-! Suspend at the rebuilt extractor before receiving the next public deletion argument. No new layout or re-encoding is required at the next call. -/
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

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}

local notation "raw_" => native s_ heap

open Lift.Companion (launch launch_runs finish finish_runs Open)
open Paper.Refresh (Decision LowerTree checkedFirst throughReport)
variable {e t : Lift.Companion.Packed 16} {back : Rows 6} {n : ExtractorMove.Mem}
  {used : ℕ} {next : ℕ → ℕ}

/-- The suspended heap and the already paid part of the compiled time are
independent of the choice of the next public base. -/
structure Reopened (rep : Rows 9 → Tree → Prop) (pivot : Cell) (send : Bool)
    (ps : List Point) (step : PhysicalStep Paper.Cache)
    (a : Tree) (cache : Paper.Cache) (table : Merger.LocatorTable) (f : Form)
    (n : ExtractorMove.Mem) (b : Tree) (e : Lift.Companion.Packed 16)
    (back frame : Rows 6) (J : Rows 9) (next : ℕ → ℕ) (used : ℕ)
    (s_ : Lift.Companion.Packed 16) (heap : Rows 9) : Prop where
  entered : q.Entered rep (Lift.Companion.native s_ heap) pivot send ps a
  native : q.Repaired rep (Lift.Companion.native s_ heap) pivot send ps step a cache table f n b
  packed : Nonempty (Lift.Companion.Open heap n (charge a b) used e back frame J next)
  paid : used≤44*charge a b+9

theorem open_rebuild (start : Start s_ arena frame heap mate)
    (entry : q.Entered rep raw_ pivot send ps a)
    (recurse : q.Recurse rep raw_ pivot send ps Q step live budget)
    (cache : Paper.Cache) (table : Merger.LocatorTable) (f : Form) :
    ∃n b e k J next used,
      (launch (rebuild Q)).Runs s_ e (7*(27*used+7)) (s_.size+2*(1+used)) ∧
      Start e k frame J next ∧ Lift.Kept heap arena mate J k next ∧
      (rebuild Q).Runs raw_ n (charge a b) ((raw_).size+budget+extra (S∪T)) ∧
      q.Reopened rep pivot send ps step a cache table f n b e k frame J next used s_ heap := by
  obtain ⟨n,b,run,done_⟩ := q.rebuild_runs entry recurse cache table f
  obtain ⟨e,k,J,next,used,sim,after,kept,paid,reuse⟩ := launch_runs start run
  exact ⟨n,b,e,k,J,next,used,sim,after,kept,run,entry,done_,reuse,paid⟩

variable {q}

theorem Reopened.handle
    (called : q.Reopened rep pivot send ps step a cache table f n b e back frame J next used s_ heap)
    (hit : p∈UpperChain b.store) :
    d.base p∈heap.keys := by
  rw [←called.native.origin.displayed] at hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
  have payload := (Merger.Physical.SourceSplice.Chain.hasPayload
    (called.entered.extends_.chain q.parent.level.cells) hc).2
  rw [←q.fork.upperHull.handles _ hc]
  exact live_base payload

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
