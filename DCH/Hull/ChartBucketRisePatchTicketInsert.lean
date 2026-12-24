module

public import DCH.Hull.ChartBucketRisePatchTicketDispatch
import Mathlib.Tactic

/-! Costed physical insertion from the reusable representation. No hit, journal legality, command-decoding or staging assumptions are needed. -/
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

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}


private theorem include_test {n before after rate j : ℕ}
    (budget : n+after≤before+rate*(j+1)) :
    n+3+after≤before+(rate+3)*(j+1) := by rw [Nat.add_mul];omega

set_option maxRecDepth 4096 in
theorem Editor.insert_point
    (old : Editor hs j s frame a cap fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p)
    (space : cap+2*births (emitAdd a p big room fresh).journal.ret≤2*degree j) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃t h price time,
      insert.Runs s t time (s.size+time) ∧ t.heap=h ∪ frame ∧ h.Disjoint frame ∧
      Editor hs j t frame b (cap+2*births plan.journal.ret) price ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project h) (t.extra (operand 105 1)) ∧
      time+credit N M b price≤credit N M a fee+(insertRate hs N M+3)*(j+1) := by
  cases old with
  | initial cold_ empty =>
    subst frame
    obtain ⟨t,next,tail,d,g,B,q,fb,n,run,heap,dis,done,layer_,pair,paid⟩ :=
      create_with hs cold_.zeroed p big (zero_arg arg) room fresh (fun _ _ _ _ => trivial)
        (carries_any (startState hs j) p big room fresh)
    have go := insert_runs cold_.check run
    rw [←done.serving.root] at layer_
    refine ⟨t,next ∪ tail,_,_,go,heap,dis,?_,layer_,
      include_test (first_credit hs limit compareTime p big room fresh _ _ paid)⟩
    refine .active (z:=Buckets.Seek.Up.initialRoot emptyIndex (singletonReport p)) done ?_ ?_
    · rw [pair];rfl
    · rw [seed_journal];exact le_rfl
  | active stored flat size =>
    obtain ⟨t,next,tail,d,g,B,q,n,run,heap,dis,done,layer_,⟨y,root_,width_⟩,paid⟩ :=
      (stored.relocate (t:=zero s) rfl (zero_extra s)).add_with limit compareTime p big room fresh
        (zero_arg arg) flat ((Nat.add_le_add_right size _).trans space) (carries_any _ p big room fresh)
    have go := insert_runs (stored.check_live (by rw [flat];simp)) run
    rw [←done.serving.root] at layer_
    exact ⟨t,next ∪ tail,_,_,go,heap,dis,
      .active done root_ (width_.trans (Nat.add_le_add_right size _)),layer_,include_test paid⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
