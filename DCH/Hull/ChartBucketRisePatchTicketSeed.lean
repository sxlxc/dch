module

public import DCH.Hull.ChartBucketRisePatchTicketFit
public import DCH.Hull.ChartEpochTicketFirstAdd
import Mathlib.Tactic

/-! Open the editor on a singleton publication with the exact charge for the first two endpoints. -/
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


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity


theorem seedFit (a : State hs baseHeap j) (p : Point)
    (names : c.tag=a.book.tag ∧ c.point=a.book.decode ∧ c.exponent=j)
    (ok : Buckets.Stream.Legal c emptyIndex [] a.book.tag [singletonReport p]) :
    Plan a c emptyIndex [.publish [] [singletonReport p]] := by
  have ready : Requests a c emptyIndex [.publish [] [singletonReport p]] :=
    ⟨⟨ok,fun _ => List.cons_ne_nil _ _⟩,trivial⟩
  have bound : 1≤degree j := Nat.one_le_pow _ _ (by decide)
  exact (ready.fit (cap:=0) (.inl rfl) names.2.1 names.1 names.2.2
    (by rw [Nat.zero_add];exact Nat.mul_le_mul_left _ bound)).1

theorem seedTarget (a : State hs baseHeap j) (p : Point)
    (names : c.tag=a.book.tag ∧ c.point=a.book.decode ∧ c.exponent=j)
    (ok : Buckets.Stream.Legal c emptyIndex [] a.book.tag [singletonReport p])
    (last : a.data.idx=(one a emptyIndex (.publish [] [singletonReport p])).ret.data) :
    a.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) := by
    rw [last,←JournalAdapter.project a names.2.1 names.1 names.2.2,
      ←Buckets.Stream.actual_eq,Buckets.Payload.tree,Buckets.First.inserted_eq rfl ok]

theorem seedCost (a : State hs baseHeap j) (p : Point) (M : ℕ)
    (level : c.exponent=j)
    (ok : Buckets.Stream.Legal c emptyIndex [] a.book.tag [singletonReport p]) :
    additional M a c emptyIndex [.publish [] [singletonReport p]]=Buckets.Stream.cost M j 1 1 0 := by
  change allowance M c emptyIndex [] a.book.tag [singletonReport p]+0=_
  exact (seed_allowance ok M).trans (congrArg (fun x => Buckets.Stream.cost M x 1 1 0) level)

theorem singletonFinal (a : State hs baseHeap j) (cmd : SCall) :
    (batch a emptyIndex [cmd]).ret.data=(one a emptyIndex cmd).ret.data ∧
    (batch a emptyIndex [cmd]).time=(one a emptyIndex cmd).time := ⟨rfl,rfl⟩


set_option maxRecDepth 4096 in
theorem seedEditor_runs
    (old : Isolated a emptyIndex [.publish [] [singletonReport p]] s h c f A fb keep)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (blank : c.pages=∅) (zero : c.potential f emptyIndex=0)
    (root : s.extra (operand 105 1)=c.root)
    (ok : Buckets.Stream.Legal c emptyIndex [] a.book.tag [singletonReport p])
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j)
    (last : a.data.idx=(one a emptyIndex (.publish [] [singletonReport p])).ret.data) :
    let clock := (one a emptyIndex (.publish [] [singletonReport p])).time
    ∃t next rest d g B q work,
      openEditor.Runs s t work (s.size+work) ∧
      t.heap=(next ∪ rest) ∪ frame ∧ (next ∪ rest).Disjoint frame ∧
      Stored a t next rest frame d g B q fb keep ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project (next ∪ rest)) d.root ∧
      a.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) ∧
      work+d.potential g a.data.idx≤Buckets.Stream.cost M j 1 1 0+
        (rate N M+21)*clock+48*(j+1)+13 := by
  have names := old.registry.naming

  have fit := seedFit a p names ok
  have pair := seedTarget a p names ok last
  have exact_ := singletonFinal a (.publish [] [singletonReport p])
  obtain ⟨t,next,rest,d,g,B,q,n,run,out,apart,done,layer_,_,paid⟩ :=
    openEditor_runs old eq dis rfl rfl blank root limit compareTime large fit (last.trans exact_.1.symm)
  have cost := seedCost a p M names.2.2 ok
  rw [zero,cost,Nat.zero_add (Buckets.Stream.cost M j 1 1 0),exact_.2] at paid
  exact ⟨t,next,rest,d,g,B,q,n,run,out,apart,done,layer_,pair,paid⟩
end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
