module

public import DCH.Hull.ChartSlotCompanionDriver
import Mathlib.Tactic

/-! Pass the copied report, displayed root and removed point directly to the extractor. -/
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


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

variable {src : Driver}

theorem external_argument (out : External d K J ps w) :
    Separate d K J ps w ∧ Lift.Live J w := by
  obtain ⟨cs,rfl,chain,rfl,handles,_,off,_⟩ := out
  refine ⟨⟨cs,rfl,chain,rfl,?_,off⟩,?_⟩
  · rw [List.map_map] at handles
    intro c hc
    exact List.map_inj_left.mp handles _ hc
  intro i eq
  cases cs with
  | nil => cases eq
  | cons c cs =>
    cases Word.ptr.inj eq
    exact chain.live _ (List.mem_map_of_mem List.mem_cons_self)

theorem init_runs (src : Driver) (ok : Descent.Ready (local37 src) J mate arena frame)
    (closed : Lift.Closed J) (base : readable d J p)
    (arg : src.reg 37=.ptr (d.base p)) (header : src.reg 4=.ptr root)
    (here : root∈J.keys) (pkt : External d K J ps (src.reg 2)) :
    ∃t,init.Runs (fetch src) t 46 src.size ∧ Start t arena frame J mate ∧
      t.reg 0=src.reg 2 ∧ t.reg 2=.ptr (d.base p) ∧ t.reg 12=.ptr root := by
  obtain ⟨t,run,eq,link,ports⟩ := Lift.clear_runs clean (fetch src) 0
  have a : t.reg 0=src.reg 2 := ports 0
  have b : t.reg 2=.ptr (d.base p) := (ports 2).trans arg
  have c : t.reg 12=.ptr root := (ports 12).trans header

  refine ⟨t,run,⟨⟨closed,?_⟩,eq.trans ok.heap,ok.dis,?_,ok.packed_,fun _ => rfl⟩,a,b,c⟩
  · intro i
    rcases (show i=0 ∨ i=2 ∨ i=12 ∨ i∈clean by fin_cases i <;> decide) with rfl|rfl|rfl|mem
    · change Lift.Live J (t.reg 0)
      rw [a]
      exact (external_argument pkt).2
    · change Lift.Live J (t.reg 2)
      rw [b]
      intro j h
      cases Word.ptr.inj h
      exact Merger.Physical.SharedHandle.Retained.read_live base.1
    · change Lift.Live J (t.reg 12)
      rw [c]
      intro j h
      cases Word.ptr.inj h
      exact here
    rw [Function.comp_apply,ports,ite_eq_left mem]
    simp [Lift.Live]
  rw [link]
  exact ok.release

theorem Separate.grow {H K J : Rows 9} (before : Separate d H K ps w)
    (ex : Extends K J) : Separate d H J ps w := by
  obtain ⟨cs,hd,ch,a,b,c⟩ := before
  exact ⟨cs,hd,ex.chain ch,a,b,c⟩

def issueReturn : Routine 28 6 := .seq 0 init (Lift.program mint)

theorem issueReturn_runs (src : Driver) (ok : Descent.Ready (local37 src) J mate arena frame)
    (closed : Lift.Closed J) (base : readable d J p)
    (arg : src.reg 37=.ptr (d.base p)) (header : src.reg 4=.ptr root)
    (here : root∈J.keys) (pkt : External d K J ps (src.reg 2)) :
    ∃t back heap next i,issueReturn.Runs (fetch src) t 89 (src.size+2) ∧
      Start t back frame heap next ∧ Extends J heap ∧ Lift.Kept J arena mate heap back next ∧
      t.reg 0=src.reg 2 ∧ t.reg 2=.ptr i ∧ t.reg 12=.ptr root ∧ Detached d heap p i ∧
      Separate d K heap ps (t.reg 0) := by
  obtain ⟨a,go,mid,u0,u2,u12⟩ := init_runs src ok closed base arg header here pkt
  obtain ⟨t,back,heap,next,i,run,ready,sub,held,h0,h2,h12,det⟩ := minted_runs mid base u2 u12
  refine ⟨t,back,heap,next,i,(Routine.seq_runs 0 go run).mono le_rfl ?_,ready,sub,held,
    h0.trans u0,h2,h12,det,?_⟩
  · have := go.output_size
    omega
  rw [h0,u0]
  exact Separate.grow (external_argument pkt).1 sub

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
