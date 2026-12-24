module

public import DCH.Hull.ChartEpochTicketStampAdd
import Mathlib.Tactic

/-! One physical insertion program from both empty and nonempty current charts, with the same amortized rate including owner writes. -/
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


open Slot.Primary.Grove (Archived original)
variable {past : Archived rep j}

def stampAdd := Routine.seq (port 0) ((Assignment.clear (port (K:=width+105) 0)).routine 6)
  (Routine.branch checkRoot firstStamped nextStamped)

theorem stamp_branch {value : Bool} (test : checkRoot.target (zero s)=some value)
    (exec : (if value then firstStamped else nextStamped).Runs (zero s) t n cap) :
    stampAdd.Runs s t (n+3) cap := by
  have clear : ((Assignment.clear (port 0)).routine 6).Runs s (zero s) 1 s.size :=
    Assignment.runs (a:=.clear (port 0)) (s:=s) rfl
  have run := Routine.branch_runs (P:=firstStamped) (Q:=nextStamped) test exec
  have bound : s.size≤cap := exec.input_size
  exact (Routine.seq_runs (port 0) clear run).mono (by omega) (max_le bound (max_le bound le_rfl))

private theorem first_payment {w after budget tm scale slack j new old rate : ℕ}
    (paid : w+after≤budget+15) (fee : budget+3≤scale*tm+slack*(j+1))
    (bounds : tm+new≤old+rate*(j+1)) :
    w+3+(after+scale*new)≤0+scale*old+(scale*rate+slack)*(j+1)+15 := by
  have h := Nat.mul_le_mul_left scale bounds
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc] at h
  rw [Nat.add_mul]
  omega


private theorem first_charge {w before after old new bill k v l j : ℕ}
    (paid : w+after≤before+k*(j+1)+15) (plus : bill+new≤old+v*j) (big : 256≤j) :
    w+(after+new)≤before+old+(k+v+(l+3))*(j+1) := by
  rw [Nat.add_mul,Nat.add_mul k,Nat.add_mul l,Nat.mul_succ v]
  omega

private theorem next_charge {w before after k l j : ℕ}
    (paid : w+after≤before+k*(j+1)+15) (big : 256≤j) :
    w+3+after≤before+(l+(k+3))*(j+1) := by
  rw [Nat.add_mul,Nat.add_mul k]
  omega

private theorem cold_bounds {n m z q : ℕ} (space : q≤7*n) :
    z+n≤0+max (7*n) m+z ∧ q≤0+max (7*n) m := by omega

private theorem only_one (a : State hs baseHeap j) (idx : Buckets.Epoch) (cmd : SCall) :
    (batch a idx [cmd]).time=(one a idx cmd).time := rfl

private theorem initial_index (hs : Merger.Spec ops rep φ C) (j : ℕ) :
    (startState hs j).data.idx=emptyIndex := rfl

set_option maxRecDepth 4096 in
theorem StampedChart.expand_to {target : Archived rep j} (old : StampedChart hs j s frame past a cap fee)
    (rates : Rates) (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1))
    (fresh : p∉a.data.live) (arg : Argument s p)
    (short : ShortQueue j (emitAdd a p big room fresh).journal.ret)
    (promote : ArchiveStep a p big room fresh past target) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    let space := cap+max (7*initialSpace j plan.primary clock) (growthRoom j plan.primary clock lines)
    ∃t m w q,stampAdd.Runs s t w (space+frame.keys.card) ∧
      StampedChart hs j t frame target b m q ∧ m≤space ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.insertBudget hs*(j+1) := by
  cases old with
  | initial cold eq clear =>
    subst past
    let init := startState hs j
    obtain ⟨t,k,d,g,n,B,run,heap,dis,mark,_,_,_,_,pair,space,paid⟩ :=
      cold.zeroed.stamp_insert hs p big (zero_arg arg) room fresh promote
    have full := stamp_branch cold.check run
    have pay := first_payment paid
      (initial_bill (v:=rates.later) (initial_clock hs p big room fresh) rates.init_eq rates.compare_eq)
      (init.add_ok p big room fresh base_mono).2.2
    have plus := extraCredit.add init rates.comparison p big room fresh
    have seed := seed_journal hs p big room fresh
    subst frame
    refine ⟨t,_,_,_,full.mono le_rfl ?_,.live heap dis mark (PairedRoot.of_first pair),?_,
      first_charge pay plus big⟩
    · rw [seed,only_one,initial_index]
      exact (cold_bounds (z:=s.heap.keys.card) space).1
    · rw [seed,only_one,initial_index]
      exact (cold_bounds (z:=s.heap.keys.card) space).2
  | live eq dis active paired =>
    obtain ⟨hits,after⟩ := short.hits (a.add p big room fresh).ret paired
    have pair : PairedRoot (a.add p big room fresh).ret.data.idx := by
      rw [(add_exact a p big room fresh).index]
      exact after
    obtain ⟨t,k,d,g,n,B,run,heap,sep,next,_,_,size,paid⟩ :=
      (active.same (zero_extra s)).add_covered rates eq dis p big room fresh (zero_arg arg) hits promote
    have full := stamp_branch (active.serving.check paired) run
    refine ⟨t,_,_,_,full.mono le_rfl ?_,.live heap sep next pair,?_,next_charge paid big⟩
    · exact Nat.add_le_add_right (Nat.add_le_add_left (le_max_right ..) _) _
    · refine size.trans (le_trans ?_ (Nat.add_le_add_left (le_max_right ..) _))
      unfold growthRoom residentRoom
      omega

theorem StampedChart.expand_archived (old : StampedChart hs j s frame past a cap fee)
    (rates : Rates) (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1))
    (fresh : p∉a.data.live) (arg : Argument s p)
    (short : ShortQueue j (emitAdd a p big room fresh).journal.ret)
    (new_ : Slot.Primary.Grove.Historical.Fresh a past p) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    let space := cap+max (7*initialSpace j plan.primary clock) (growthRoom j plan.primary clock lines)
    ∃t m w q,stampAdd.Runs s t w (space+frame.keys.card) ∧
      StampedChart hs j t frame (Slot.Primary.Grove.Historical.after a past p big room fresh) b m q ∧ m≤space ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.insertBudget hs*(j+1) := by
  exact old.expand_to rates p big room fresh arg short (.archived new_)

theorem StampedChart.expand_queue (old : StampedChart hs j s frame (original a) a cap fee)
    (rates : Rates) (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1))
    (fresh : p∉a.data.live) (arg : Argument s p)
    (short : ShortQueue j (emitAdd a p big room fresh).journal.ret) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    let space := cap+max (7*initialSpace j plan.primary clock) (growthRoom j plan.primary clock lines)
    ∃t m w q,stampAdd.Runs s t w (space+frame.keys.card) ∧
      StampedChart hs j t frame (original b) b m q ∧ m≤space ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.insertBudget hs*(j+1) := by
  exact old.expand_to rates p big room fresh arg short .current

theorem StampedChart.expand (old : StampedChart hs j s frame (original a) a cap fee)
    (rates : Rates) (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1))
    (fresh : p∉a.data.live) (arg : Argument s p) (few : a.data.live.card+1<2*rankBudget j) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    let space := cap+max (7*initialSpace j plan.primary clock) (growthRoom j plan.primary clock lines)
    ∃t m w q,stampAdd.Runs s t w (space+frame.keys.card) ∧
      StampedChart hs j t frame (original b) b m q ∧ m≤space ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.insertBudget hs*(j+1) := by
  exact old.expand_queue rates p big room fresh arg (ShortQueue.add a p big room fresh few)

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
