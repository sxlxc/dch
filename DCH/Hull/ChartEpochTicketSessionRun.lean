module

public import DCH.Hull.ChartEpochTicketSessionTrace
import Mathlib.Tactic

/-! Queries restore the private state. Only an edit changes the credit and the history count. -/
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

variable {xs : List Action}

private theorem uncons {d : Bool} {n : ℕ} {rs : List Request}
    (ok : Allowed j S n ((d,p)::rs)) :
    Allowed j S n [(d,p)] ∧ Allowed j ((editOp d p).apply S) (editsCount d n) rs := by
  cases d with
  | false => exact ⟨⟨ok.1,ok.2.1,ok.2.2.1,trivial⟩,ok.2.2.2⟩
  | true => exact ⟨⟨ok.1,ok.2.1,trivial⟩,ok.2.2⟩

private theorem invoice (rates : Rates) (hs : Merger.Spec ops rep φ C) (j n : ℕ)
    (d : Bool) (p : Point) (rs : List Request) :
    bill rates hs j n ((d,p)::rs)=bill rates hs j n [(d,p)]+bill rates hs j (editsCount d n) rs := by
  cases d <;> simp [bill,editsCount]

theorem advance (rates : Rates) (big : 256≤j) (d : Bool) (p : Point)
    (old : RootedChart hs j (inside u) frame (forest a) a cap fee)
    (ok : Allowed j a.data.live a.data.count [(d,p)]) :
    ∃v w,∃ b : State hs baseHeap j,∃m q,
      (write d).Runs (enter u p) v w (u.size+w) ∧
      RootedChart hs j (inside v) frame (forest b) b m q ∧
      b.data.live=(editOp d p).apply a.data.live ∧ b.data.count=editsCount d a.data.count ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+bill rates hs j a.data.count [(d,p)] := by
  obtain ⟨t,w,b,m,q,trace,ready,live,count,paid⟩ := Forest.execute rates big old ok
  obtain ⟨z,k,l,eq,step,last⟩ := trace
  have same : z=t ∧ l=0 ∧ z.size≤(inside u).size+w := last
  rw [same.1] at step
  obtain ⟨v,go,out⟩ := written step ready
  exact ⟨v,w,b,m,q,go.mono (by omega) le_rfl,out,live,count,paid⟩

set_option maxRecDepth 4096 in
theorem run (rates : Rates) (big : 256≤j)
    (old : RootedChart hs j (inside u) frame (forest a) a cap fee)
    (ok : Allowed j a.data.live a.data.count (updates xs)) :
    ∃v w,∃ b : State hs baseHeap j,∃m q,
      Calls j (u.size+w+pathTime j) a.data.live u v w xs ∧
      RootedChart hs j (inside v) frame (forest b) b m q ∧
      b.data.live=LowHistory.result a.data.live (updates xs) ∧
      b.data.count=LowHistory.issued a.data.count (updates xs) ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+bill rates hs j a.data.count (updates xs) := by
  induction xs generalizing u a cap fee with
  | nil => exact ⟨u,0,a,_,_,.done (Nat.le_add_right _ _),old,rfl,rfl,by simp [updates,bill]⟩
  | cons cmd xs ih =>
    cases cmd with
    | update d p =>
      rw [updates] at ok
      obtain ⟨now,tail⟩ := uncons ok
      obtain ⟨v,m,b,x,y,go,next,live,count,paid⟩ := advance rates big d p old now
      obtain ⟨t,w,c,k,g,seq,last,eq,number,cost⟩ := ih next (by rw [live,count];exact tail)
      rw [live] at eq seq
      rw [count] at number cost
      refine ⟨t,m+w,c,k,g,.update (go.mono le_rfl ?_) (seq.enlarge ?_),last,eq,number,?_⟩
      · omega
      · have le := go.output_size
        omega
      · rw [updates,invoice]
        omega
    | vertical q =>
      have ready := old.change (t:=inside (enter u (q.num,q.den))) rfl (kept ..)
      obtain ⟨v,ans,go,heap,next,out,correct⟩ := ready.read_max big q (enter_arg ..)
      obtain ⟨t,w,c,k,g,seq,last,eq,number,cost⟩ := ih next ok
      have size : v.size=u.size := congrArg (fun h : Rows 6 => h.keys.card) heap
      rw [size] at seq
      refine ⟨t,w,c,k,g,.vertical q (go.mono le_rfl ?_) heap out correct seq,last,eq,number,cost⟩
      exact Nat.add_le_add_right (Nat.le_add_right ..) _
    | contact p =>
      have ready := old.change (t:=inside (enter u p)) rfl (kept ..)
      obtain ⟨v,ans,go,heap,next,out,correct⟩ := ready.read_contact big p (enter_arg ..)
      obtain ⟨t,w,c,k,g,seq,last,eq,number,cost⟩ := ih next ok
      have size : v.size=u.size := congrArg (fun h : Rows 6 => h.keys.card) heap
      rw [size] at seq
      refine ⟨t,w,c,k,g,.contact p (go.mono le_rfl ?_) heap out correct seq,last,eq,number,cost⟩
      exact (Nat.le_add_right u.size w).trans (Nat.le_add_right ..)

end Session
end Mixed.Forest

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
