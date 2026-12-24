module

public import DCH.Hull.ChartEpochTicketArenaProgram
import Mathlib.Tactic

/-! The release reserve telescopes through ordinary requests and global rebuilds. -/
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


namespace Rebuild







private theorem cost_le (A B c j l n rate : ℕ) (bound : rate≤c*(j+1)) :
    22*(A*(4*j^4))+rate*l+5+1384*n+(2*B+329)≤
      (22*A*4+(2*B+334)+c+1384)*(1+n+j^4+(j+1)*l) := by
  let a := 22*A*4
  let b := 2*B+334
  have low := Nat.mul_le_mul_right l bound
  rw [Nat.mul_assoc] at low
  have pay : 22*(A*(4*j^4))=a*j^4 := by simp only [a,Nat.mul_assoc]
  rw [pay]
  conv_rhs => rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have x := Nat.mul_le_mul_right n (by omega : 1384≤a+b+c+1384)
  have y := Nat.mul_le_mul_right (j^4) (by omega : a≤a+b+c+1384)
  have z := Nat.mul_le_mul_right ((j+1)*l) (by omega : c≤a+b+c+1384)
  unfold a b at *
  omega

theorem cost_bound (hs : Merger.Spec ops rep φ C) :
    ∃C,∀j l n,cost hs j l n ≤ C*(1+n+j^4+(j+1)*l) := by
  obtain ⟨c,h⟩ := rate_bound measured hs
  exact ⟨_,fun j l n => cost_le (Mixed.initialRate measured hs) width c j l n _ (h j)⟩

theorem size_le : source.size≤caller.keys.card+reserve source caller past a fee R := by
  unfold reserve payment
  omega

set_option maxRecDepth 6000 in
theorem execute (big : 256≤j)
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
      18*w+reserve t caller future b q U≤
        reserve source caller past a fee R+22*bill measured hs j (Mixed.Forest.Session.updates actions) := by
  obtain ⟨t,w,b,m,q,future,U,l,seq,final_,eq,low,high,paid⟩ :=
    old.execute measured big legal enough room lim
  rw [reserve_eq big,reserve_eq big] at paid
  exact ⟨t,w,b,m,q,future,U,l,seq,final_,eq,low,high,by omega⟩

theorem dispose (old : Ready source caller past a cap fee R n) :
    ∃t w,(Arena.sweep total 6).Runs source t w source.size ∧ t.heap=caller ∧
      w≤reserve source caller past a fee R+1 := by
  obtain ⟨t,run,heap,_⟩ := old.release
  exact ⟨t,_,run,heap,Nat.add_le_add_right (Nat.le_add_left ..) _⟩

end Rebuild

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
