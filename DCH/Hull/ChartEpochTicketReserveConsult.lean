module

public import DCH.Hull.ChartEpochTicketReserveScrub
import Mathlib.Tactic

/-! Query runs return the original chart, including all links and private rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift hiding Host logical
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}




namespace LocalArena
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

set_option maxRecDepth 6000

abbrev regs := (width+105)+26+24+8

theorem scrub_argument (s : Home) (p : Point) : scrub (input s p)=scrub s := by
  have eq : (scrub (input s p)).reg=(scrub s).reg := by
    funext i
    rw [cleaned,cleaned]
    split_ifs with hi
    · have le := input_index hi
      have n1 : i≠Arena.port (Arena.port (1 : Fin total)) :=
        fun e => (by rw [e] at le;exact (by decide : ¬9≤1) le)
      have n2 : i≠Arena.port (Arena.port (2 : Fin total)) :=
        fun e => (by rw [e] at le;exact (by decide : ¬9≤2) le)
      simp only [input,Store.put,Function.update_of_ne n2,Function.update_of_ne n1]
    rfl
  exact congrArg (fun g => PointerMachine.Store.mk g s.heap) eq

theorem result_regs (s : Home) (v : Machine) {ans : Option Point}
    (ok : PointReply (bank v) ans) : PointReply (K:=regs) (answered s v) ans := by
  cases ans with
  | none => exact (answered_reg s v 0).trans ok
  | some p => exact ⟨(answered_reg s v 0).trans ok.1,(answered_reg s v 1).trans ok.2.1,
      (answered_reg s v 2).trans ok.2.2⟩

theorem reg_eq (s : Home) (v : Machine) :
    (core (answered s v)).reg=v.reg := funext (answered_reg s v)

theorem restored_regs (s : Home) (z : DeskState)
    (keep : (inside z).extra=(work (placed s)).extra) :
    scrub (answered s (z.extend (up (placed s))))=scrub s := by
  let y := z.extend (up (placed s))
  have regs : Held (placed s) y := by
    refine ⟨?_,banked _ _⟩
    unfold work y;rw [bank_back];exact keep
  have same : Held y (core (answered s y)) := held_of_reg (reg_eq _ _)
  exact scrub_ext rfl (answered_head ..) ⟨same.chart.trans regs.chart,
    same.table.1.trans regs.table.1,same.table.2.trans regs.table.2,
    same.table.3.trans regs.table.3⟩

theorem Resident.consult (ok : Resident home caller past a cap fee R n)
    (p : Point) (op : Routine (depth+26) 6) (time peak : ℕ) (post : Option Point → Prop)
    (serve : ∀{y : Machine} {f : Rows 6}, Ready y f past a cap fee R n → Given y p →
      ∃z : DeskState,∃ans,op.Runs (bank y) z time (y.size+peak) ∧
        z.heap=y.heap ∧ (inside z).extra=(work y).extra ∧ PointReply z ans ∧ post ans) :
    ∃t ans,(query (op.bank 24)).Runs (input home p) t (time+4) (home.size+1+peak) ∧
      scrub t=scrub home ∧ PointReply (K:=regs) t ans ∧ post ans := by
  let m := input home p
  let y := placed m
  have active := ok.given p
  obtain ⟨f,off,old⟩ := active.ready.begin_
  have arg : Given y p := by
    unfold y placed m
    rw [logical_input,entry_input]
    exact argument _ _
  obtain ⟨z,ans,go,heap,save,reply,after⟩ := serve old arg
  have run := query_runs m (op.bank 24) active.ready.closed (bank_run (u:=y) go) heap
  refine ⟨_,ans,run,(restored_regs m z save).trans (scrub_argument _ _),result_regs _ _ ?_,after⟩
  rw [bank_back];exact reply

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
