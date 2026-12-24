module

public import DCH.Hull.ChartEpochTicketExtend
import Mathlib.Tactic

/-! Insertion starts from an empty chart or a marked collection of physical blocks. The new block invariant is carried through the same paid publication run. -/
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

variable {src₀ dst₀ : Shape j}

inductive RootedChart (hs : Merger.Spec ops rep φ C) (j : ℕ) (s : Work 105) (frame : Rows 6)
    (roots : Shape j) : State hs baseHeap j → ℕ → ℕ → Prop where
  | initial (old : Cold s j) (eq : s.heap=frame) (clear : ∀d db m H,roots d db m H) :
      RootedChart hs j s frame roots (startState hs j) 0 0
  | live {a : State hs baseHeap j} {h : Rows 6} {c : Config} {f : Fleet} {A : ArchiveRows}
      (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame) (old : Marked a s h c f A roots)
      (pair : PairedRoot a.data.idx) :
      RootedChart hs j s frame roots a (c.space h f) (c.potential f a.data.idx)

theorem RootedChart.low (start : RootedChart hs j s frame src₀ a cap fee) :
    Low hs j s frame a cap fee := by
  cases start with
  | initial cold eq _ => exact .initial cold eq
  | live eq dis active pair => exact .live eq dis active.serving pair

theorem Marked.same (old : Marked a s h c f A src₀) (same : t.extra=s.extra) :
    Marked a t h c f A src₀ := by
  refine ⟨?_,?_,?_⟩ <;> rw [same]
  · exact old.stored
  · exact old.root
  · exact old.index

theorem RootedChart.argument (old : RootedChart hs j s frame src₀ a cap fee) (p : Point) :
    RootedChart hs j (nextRequest s p) frame src₀ a cap fee := by
  cases old with
  | initial cold eq clear =>
    refine .initial ⟨?_,?_⟩ eq clear <;> rw [next_private]
    · exact cold.level
    · exact cold.empty
  | live eq dis active pair => exact .live eq dis (active.same (next_private s p)) pair

private theorem start_payment {w after budget tm scale slack j new old rate : ℕ}
    (paid : w+after≤budget) (fee : budget+3≤scale*tm+slack*(j+1))
    (bounds : tm+new≤old+rate*(j+1)) :
    w+3+(after+scale*new)≤0+scale*old+(scale*rate+slack)*(j+1) := by
  have h := Nat.mul_le_mul_left scale bounds
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc] at h
  rw [Nat.add_mul]
  omega

private theorem cold_bounds {n m z q : ℕ} (space : q≤7*n) :
    z+n≤0+max (7*n) m+z ∧ q≤0+max (7*n) m := by omega

private theorem only_one (a : State hs baseHeap j) (idx : Buckets.Epoch) (cmd : SCall) :
    (batch a idx [cmd]).time=(one a idx cmd).time := rfl

private theorem initial_index (hs : Merger.Spec ops rep φ C) (j : ℕ) :
    (startState hs j).data.idx=emptyIndex := rfl

set_option maxRecDepth 4096 in
theorem RootedChart.expand_queue (old : RootedChart hs j s frame src₀ a cap fee)
    (rates : Rates) (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1))
    (fresh : p∉a.data.live) (arg : Argument s p)
    (short : ShortQueue j (emitAdd a p big room fresh).journal.ret)
    (carry : Carries a p big room fresh src₀ dst₀) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    let space := cap+max (7*initialSpace j plan.primary clock) (growthRoom j plan.primary clock lines)
    ∃t m w q,add.Runs s t w (space+frame.keys.card) ∧
      RootedChart hs j t frame dst₀ b m q ∧ m≤space ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.insertBudget hs*(j+1) := by
  cases old with
  | initial cold eq clear =>
    let init := startState hs j
    obtain ⟨t,k,d,g,n,B,run,heap,dis,mark,_,_,_,_,pair,space,paid⟩ :=
      cold.zeroed.add_with hs p big (zero_arg arg) room fresh clear carry
    have full := add_branch cold.check run
    have pay := start_payment paid
      (initial_bill (v:=rates.later) (initial_clock hs p big room fresh) rates.init_eq rates.compare_eq)
      (init.add_ok p big room fresh base_mono).2.2
    have plus := extraCredit.add init rates.comparison p big room fresh
    have seed := seed_journal hs p big room fresh
    subst frame
    refine ⟨t,_,_,_,full.mono le_rfl ?_,.live heap dis mark (PairedRoot.of_first pair),?_,
      first_pay pay plus⟩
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
      (active.same (zero_extra s)).add_covered rates eq dis p big room fresh (zero_arg arg) hits carry
    have full := add_branch (active.serving.check paired) run
    refine ⟨t,_,_,_,full.mono le_rfl ?_,.live heap sep next pair,?_,next_pay paid⟩
    · exact Nat.add_le_add_right (Nat.add_le_add_left (le_max_right ..) _) _
    · refine size.trans (le_trans ?_ (Nat.add_le_add_left (le_max_right ..) _))
      unfold growthRoom residentRoom
      omega

theorem RootedChart.expand (old : RootedChart hs j s frame src₀ a cap fee)
    (rates : Rates) (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1))
    (fresh : p∉a.data.live) (arg : Argument s p) (few : a.data.live.card+1<2*rankBudget j)
    (carry : Carries a p big room fresh src₀ dst₀) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    let space := cap+max (7*initialSpace j plan.primary clock) (growthRoom j plan.primary clock lines)
    ∃t m w q,add.Runs s t w (space+frame.keys.card) ∧
      RootedChart hs j t frame dst₀ b m q ∧ m≤space ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.insertBudget hs*(j+1) := by
  exact old.expand_queue rates p big room fresh arg (ShortQueue.add a p big room fresh few) carry

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
