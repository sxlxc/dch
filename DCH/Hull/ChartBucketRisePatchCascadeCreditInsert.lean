module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditCold
public import DCH.Hull.ChartBucketRisePatchCascadeCreditRemove
import Mathlib.Tactic

/-! A single insertion program checks for a fresh directory. Both branches return the editor interface, pending deletions, and a funded directory. -/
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


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
open Perturb Filter
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier

open Rise.Adapter.FullEdit (accountIndex)

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}

open Slot.Primary
open Grove (Archived ArchivedForest original)
open Grove.Historical (Fresh)
open Grove.Cleanup (perPath time space Bill)
variable {past target : Archived rep j} {big : 256≤j} {live : p∈a.data.live}
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
local notation "lift_runs" => JournalAdapter.InPlace.Expanded.bank_runs


def cascadeInsert := Routine.seq (port 0) ((Assignment.clear (port 0)).routine 6)
  (Routine.branch splitCheck splitCreate cascadeAppend)

private theorem mapped_test {U V : ℕ} (ι : Fin U ↪ Fin V) (s : PointerMachine.Store V 6)
    (i j : Fin U) :
    (Comparison.equal (ι i) (ι j)).target s=(Comparison.equal i j).target (RegisterMap.gather ι s) :=
  rfl

theorem cascade_choose {value : Bool} (test : checkRoot.target (zero (narrow wide))=some value)
    (exec : (if value then splitCreate else cascadeAppend).Runs (splitZero wide) next_ n cap) :
    cascadeInsert.Runs wide next_ (n+3) (wide.size+(n+3)) := by
  have clear : ((Assignment.clear (port 0)).routine 6).Runs wide (splitZero wide) 1 wide.size :=
    Assignment.runs (a:=.clear (port 0)) (s:=wide) rfl
  rw [←narrow_zero] at test
  have actual : splitCheck.target (splitZero wide)=some value := by
    rw [splitCheck,mapped_test]
    exact test
  have run := Routine.branch_runs (P:=splitCreate) (Q:=cascadeAppend) actual exec
  have bound : wide.size≤cap := exec.input_size
  exact ((Routine.seq_runs (port 0) clear run).mono
    (by omega : 1+1+(n+1)≤n+3) (max_le bound (max_le bound le_rfl))).peak_by_time

private theorem cold_price {time before after fee j : ℕ}
    (paid : time-15+after≤before+fee*(j+1))
    (early : 15≤time) :
    time+3+after≤before+(fee+18)*(j+1) := by rw [Nat.add_mul];omega

theorem cascadeCredit_original (N M n : ℕ) (a : State hs baseHeap j) (fee : ℕ) :
    cascadeCredit N M n a fee (original a) = weighted N M a (fee+Rise.splitFund M j a.data.idx) := by
  rw [cascadeCredit,outstanding_original,Nat.zero_mul,Nat.add_zero]

private theorem cold_invoice (a b : State hs baseHeap j) (price time n : ℕ)
    (paid : time-15+weighted N M b (price+Rise.splitFund M j b.data.idx)≤
      weighted N M a (0+Rise.splitFund M j a.data.idx)+priceMultiple M*insertRate hs (cascadeRate N M) M*(j+1))
    (early : 15≤time) :
    time+3+cascadeCredit N M n b price (original b)≤
      cascadeCredit N M n a 0 (original a)+(priceMultiple M*insertRate hs (cascadeRate N M) M+18)*(j+1) := by
  rw [cascadeCredit_original,cascadeCredit_original]
  exact cold_price (fee:=priceMultiple M*insertRate hs (cascadeRate N M) M) paid early

private theorem warm_price {time before after fee j k : ℕ}
    (paid : time+after≤before+fee*(j+1)+15) :
    time+3+(after+k)≤before+k+(fee+18)*(j+1) := by rw [Nat.add_mul];omega

set_option maxRecDepth 4096 in
theorem MarkedEditor.cascade_insert
    (old : MarkedEditor hs j (narrow wide) frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (n : ℕ) (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument (narrow wide) p) (absent : p∉pendingPoints a past) :
    let b := (a.add p big room fresh).ret
    ∃u h fresh₀ price time,
      cascadeInsert.Runs wide u time (wide.size+time) ∧ u.heap=h ∪ frame ∧ h.Disjoint frame ∧
      MarkedEditor hs j (narrow u) frame fresh₀ b price ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project h) ((narrow u).extra (operand 105 1)) ∧
      pendingPoints b fresh₀=pendingPoints a past ∧
      time+cascadeCredit N M n b price fresh₀≤
        cascadeCredit N M n a fee past+(priceMultiple M*insertRate hs (cascadeRate N M) M+18)*(j+1) := by
  have arg₀ : Argument (narrow (splitZero wide)) p := by rw [narrow_zero];exact zero_arg arg
  cases old with
  | initial cold_ empty => as_aux_lemma =>
    subst frame
    have init : Cold (narrow (splitZero wide)) j := by rw [narrow_zero];exact cold_.zeroed
    obtain ⟨t,next,tail,d,g,B,q,fb,w,run,heap,dis,done,layer_,pair,lower,paid⟩ :=
      create_marked hs init p big arg₀ room fresh .current
    obtain ⟨u,front,rfl⟩ := lift_runs (splitZero wide) run
    have go := cascade_choose cold_.check front
    rw [←done.serving.root] at layer_
    have bill := cascade_first hs limit compareTime p big room fresh _ _ pair paid
    refine ⟨u,next ∪ tail,_,_,_,go,heap,dis,.active done ?_,layer_,
      (tracked_empty _).trans (tracked_empty _).symm,?_⟩
    · rw [pair];simp [Buckets.First.target]
    · exact cold_invoice _ _ _ _ _ bill lower
  | active stored live => as_aux_lemma =>
    have here := not_archived fresh absent
    have same₀ : (narrow (splitZero wide)).extra=(narrow wide).extra := by
      rw [narrow_zero];exact zero_extra _
    obtain ⟨t,next,tail,d,g,B,q,w,run,heap,dis,done,layer_,ready,paid⟩ :=
      (stored.relocate (t:=narrow (splitZero wide)) rfl same₀).cascade_append limit compareTime p big
        room fresh arg₀ live (.archived here)
    have go := cascade_choose (stored.check_live live) run
    have same := stored.pending_add here big room fresh
    rw [←done.serving.root] at layer_
    refine ⟨t,next ∪ tail,_,_,_,go,heap,dis,.active done ready,layer_,same,?_⟩
    dsimp only [cascadeCredit]
    rw [←pending_count done.history,same,pending_count stored.history]
    exact warm_price paid


end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
