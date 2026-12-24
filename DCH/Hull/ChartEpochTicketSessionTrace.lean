module

public import DCH.Hull.ChartEpochTicketSessionEdit
import Mathlib.Tactic

/-! Interleave the two fixed query programs with an epoch's edits. Query time is kept separate and their stack is reused. -/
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

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open VerticalFold (SmallReply smallPort)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open Incremental.ResidentBase (Image)
variable {cap fee : ℕ} {roots : Shape j}


open LowHistory (Request)
open Parametric.Outer Kinetic.Tournament

namespace Mixed.Forest
namespace Session
variable {u v y : DeskState} {S : Finset Point} {w peak : ℕ}

inductive Action where
  | update (del : Bool) (p : Point)
  | vertical (q : Ratio)
  | contact (p : Point)

def updates : List Action → List Request
  | [] => []
  | .update del p::xs => (del,p)::updates xs
  | _::xs => updates xs

/-- Every answer is read out before the next operation changes the public
ports. The work parameter bills edits only. The other two constructors
give the worst-case cost of each query, with no access to edit credit. -/
inductive ProgramCalls (prog : Update) (j : ℕ) (peak : ℕ) :
    Finset Point → DeskState → DeskState → ℕ → List Action → Prop where
  | done {S : Finset Point} {u : DeskState} (small : u.size≤peak) : ProgramCalls prog j peak S u u 0 []
  | update {S : Finset Point} {u v y : DeskState} {d : Bool} {p : Point} {m n : ℕ} {xs : List Action}
      (run : (writeWith prog d).Runs (enter u p) v m peak)
      (tail : ProgramCalls prog j peak ((editOp d p).apply S) v y n xs) :
      ProgramCalls prog j peak S u y (m+n) (.update d p::xs)
  | vertical {S : Finset Point} {u v y : DeskState} {ans : Option Point} {n : ℕ} {xs : List Action} (q : Ratio)
      (run : readMax.Runs (enter u (q.num,q.den)) v (readTime j) peak)
      (heap : v.heap=u.heap) (reply : PointReply v ans)
      (correct : DirectionalAnswer S q.value ans)
      (tail : ProgramCalls prog j peak S v y n xs) :
      ProgramCalls prog j peak S u y n (.vertical q::xs)
  | contact {S : Finset Point} {u v y : DeskState} {ans : Option Point} {n : ℕ} {xs : List Action} (p : Point)
      (run : readContact.Runs (enter u p) v (touchTime j) peak)
      (heap : v.heap=u.heap) (reply : PointReply v ans)
      (correct : ContactResult S p ans)
      (tail : ProgramCalls prog j peak S v y n xs) :
      ProgramCalls prog j peak S u y n (.contact p::xs)

abbrev Calls := ProgramCalls edit

variable {xs : List Action} {prog : Update}

theorem ProgramCalls.enlarge (seq : ProgramCalls prog j peak S u v w xs) (more : peak≤cap) :
    ProgramCalls prog j cap S u v w xs := by
  induction seq with
  | done small => exact .done (small.trans more)
  | update run _ ih => exact .update (run.mono le_rfl more) ih
  | vertical q run heap reply correct _ ih =>
    exact .vertical q (run.mono le_rfl more) heap reply correct ih
  | contact p run heap reply correct _ ih =>
    exact .contact p (run.mono le_rfl more) heap reply correct ih

end Session
end Mixed.Forest

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
