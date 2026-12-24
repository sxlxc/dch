module

public import DCH.Hull.ChartEpochTicketRehome
import Mathlib.Tactic

/-! Read the publication arguments from the journal cursor and route the actual report and retirement stack heads. -/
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
open Slot.Primary.Lift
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

def planter : Driver (width+105) :=
  ⟨machine.cursor,invoke 105 bootstrap,temp.remove⟩

def source (s : Work 105) (i : ℕ) (r : Driver.Row) :=
  localStore (launch (planter.loaded s i r))

theorem source_eq (s : Work 105) (i r) : (source s i r).heap=s.heap :=
  (planter.loaded_ports s i r).1

theorem stop_checked (old : Prepared a idx [] s h c f A) :
    ∃t,planter.Checked s t 6 s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      Prepared a idx [] t h c f A := by
  obtain ⟨v,init_,start,priv,flag⟩ := planter.flag_runs s
  have stop := flag.test
  have done : v.extra planter.cursor=.nil := by rw [priv];exact old.empty
  simp only [done,ne_eq,not_true_eq_false,decide_false] at stop
  have size : v.size=s.size := congrArg (fun h => h.keys.card) start
  exact ⟨v,⟨v,1,init_,(Routine.while_done stop).mono le_rfl size.le,le_rfl,le_rfl⟩,
    start,priv,old.transfer priv⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
