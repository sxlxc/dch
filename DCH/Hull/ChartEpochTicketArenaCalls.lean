module

public import DCH.Hull.ChartEpochTicketRecoveryCalls
public import DCH.Hull.ChartEpochTicketArenaDispose
import Mathlib.Tactic

/-! Simulate an entire mixed history in one tracked arena. Every query keeps its own worst-case time. -/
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

namespace Tracked
open ArenaChart
abbrev Memory8 := Host total
variable {caller : Rows 8} {source dest : Memory8}
def input (u : Memory8) (p : Point) :=
  (u.put (Arena.port 1) (.scalar p.1)).put (Arena.port 2) (.scalar p.2)

theorem logical_input (u : Memory8) (p : Point) : logical (input u p)=enter (logical u) p := by
  have put (s : Memory8) (d : Fin total) (w : Word) :
      logical (s.put (Arena.port d) w)=(logical s).put d w := by
    simp only [logical,Store.put]
    congr 1
    funext i
    by_cases h : i=d
    · subst i;simp
    simp [h,Arena.port]
  rw [input,put,put];rfl

theorem guarded (old : Listed source caller) (p : Point) : Listed (input source p) caller :=
  (old.put 1 _ (Protection.scalar_avoids _ _)).put 2 _ (Protection.scalar_avoids _ _)

def write (d : Bool) := Arena.program (edit d)
def vertical := Arena.program (readMax.bank 24)
def contact := Arena.program (readContact.bank 24)

inductive Calls (j : ℕ) (peak : ℕ) :
    Finset Point → Memory8 → Memory8 → ℕ → List Action → Prop where
  | done {S : Finset Point} {u : Memory8} (small : u.size≤peak) : Calls j peak S u u 0 []
  | update {S : Finset Point} {u v y : Memory8} {d : Bool} {p : Point} {m n : ℕ} {xs : List Action}
      (run : (write d).Runs (input u p) v m peak)
      (tail : Calls j peak ((editOp d p).apply S) v y n xs) :
      Calls j peak S u y (m+n) (.update d p::xs)
  | vertical {S : Finset Point} {u v y : Memory8} {ans : Option Point} {n : ℕ} {xs : List Action} (q : Ratio)
      (run : (Tracked.vertical).Runs (input u (q.num,q.den)) v (18*readTime j) peak)
      (heap : (logical v).heap=(logical u).heap) (reply : PointReply (bank (logical v)) ans)
      (correct : DirectionalAnswer S q.value ans)
      (tail : Calls j peak S v y n xs) :
      Calls j peak S u y n (.vertical q::xs)
  | contact {S : Finset Point} {u v y : Memory8} {ans : Option Point} {n : ℕ} {xs : List Action} (p : Point)
      (run : (Tracked.contact).Runs (input u p) v (18*touchTime j) peak)
      (heap : (logical v).heap=(logical u).heap) (reply : PointReply (bank (logical v)) ans)
      (correct : ContactResult S p ans)
      (tail : Calls j peak S v y n xs) :
      Calls j peak S u y n (.contact p::xs)

theorem height {s t : Memory8} (same : (logical t).heap=(logical s).heap) : t.size=s.size := by
  rw [←logical_size,←logical_size s,Store.size,same];rfl

theorem invoke {P : Code} {v : Machine} {m : ℕ} (old : Listed source caller)
    (go : P.Runs (enter (logical source) p) v m peak) :
    ∃t,(Arena.program P).Runs (input source p) t (18*m) peak ∧ logical t=v ∧ Listed t caller ∧
      18*m+payment t caller≤payment source caller+22*m := by
  rw [←logical_input] at go
  obtain ⟨t,run,eq,listed⟩ := (guarded old p).edit go
  refine ⟨t,run,eq,listed,old.cost ?_⟩
  have lim := go.peak_by_time.output_size
  rw [←eq,logical_size,logical_size] at lim
  exact lim

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
