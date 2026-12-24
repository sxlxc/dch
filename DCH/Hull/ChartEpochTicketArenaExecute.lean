module

public import DCH.Hull.ChartEpochTicketArenaTrace
public import DCH.Hull.ChartEpochTicketRecoveryHistory
import Mathlib.Tactic

/-! Charge a complete sweep against physical edits in the same mixed request history. -/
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
variable {caller : Rows 8} {source dest : Memory8}


def Ready (source : Memory8) (caller : Rows 8) (past : Archived rep j)
    (a : State hs baseHeap j) (cap fee : ℕ) (R : Finset Point) (n : ℕ) :=
  Listed source caller ∧
    Restoration.Ready (logical source) (Arena.project caller) past a cap fee R n

def potential (rates : Rates) (source : Memory8) (caller : Rows 8) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) (R : Finset Point) :=
  22*credit rates a fee past R+payment source caller

theorem Ready.initial (hs : Merger.Spec ops rep φ C) (cold : Cold (work (logical source)) j)
    (root_ : (logical source).reg (mount 0)=.nil) (count : (logical source).reg (mount 16)=.nil)
    (power : (logical source).reg (mount 17)=.nil)
    (head : source.reg (Arena.head total)=.nil) (clear : source.reg (Arena.null total)=.nil)
    (plain : Protection.Values source.heap.keys (logical source).reg) :
    Ready source source.heap (original (startState hs j)) (startState hs j) 0 0 ∅ 0 :=
  ⟨Listed.initial source head clear plain,Restoration.Ready.initial hs cold root_ count power⟩

theorem Ready.boot (hs : Merger.Spec ops rep φ C) (cold : ∀i,source.reg i=.nil) :
    Ready source source.heap (original (startState hs 256)) (startState hs 256) 0 0 ∅ 0 := by
  refine Ready.initial hs (Cold.start (fun i => cold _)) (cold _) (cold _) (cold _)
    (cold _) (cold _) ?_
  intro i
  rw [show (logical source).reg i=.nil from cold _]
  exact Protection.nil_avoids _

theorem Ready.release (old : Ready source caller past a cap fee R n) :
    ∃t,(Arena.sweep total 6).Runs source t (payment source caller+1) source.size ∧
      t.heap=caller ∧ t.reg (Arena.head total)=.nil ∧ t.reg (Arena.null total)=.nil ∧
      (logical t).reg=(logical source).reg :=
  old.1.dispose

set_option maxRecDepth 6000 in
theorem Ready.execute (rates : Rates) (big : 256≤j)
    (old : Ready source caller past a cap fee R n)
    (legal : Legal (a.data.live ∪ R) (Mixed.Forest.Session.updates actions))
    (enough : a.data.count+R.card≤count)
    (room : Within j (LowHistory.issued count (Mixed.Forest.Session.updates actions)))
    (lim : n+(pendingPoints a past).card+2*(Mixed.Forest.Session.updates actions).length≤2^(j+1)) :
    ∃t w,∃b : State hs baseHeap j,∃m q future U l,
      Calls j (source.size+w+pathTime j) (a.data.live ∪ R) source t (18*w) actions ∧
      Ready t caller future b m q U l ∧
      b.data.live ∪ U=LowHistory.result (a.data.live ∪ R) (Mixed.Forest.Session.updates actions) ∧
      b.data.count+U.card≤LowHistory.issued count (Mixed.Forest.Session.updates actions) ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2*(Mixed.Forest.Session.updates actions).length ∧
      18*w+potential rates t caller future b q U≤
        potential rates source caller past a fee R+22*bill rates hs j (Mixed.Forest.Session.updates actions) := by
  obtain ⟨v,w,b,m,q,future,U,l,seq,final_,eq,low,high,paid⟩ :=
    Restoration.execute rates big old.2 legal enough room lim
  rw [logical_size] at seq
  obtain ⟨t,calls,project,after,charged⟩ := simulate seq old.1 rfl
  refine ⟨t,w,b,m,q,future,U,l,calls,⟨after,project.symm ▸ final_⟩,eq,low,high,?_⟩
  unfold potential
  omega

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
