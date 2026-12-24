module

public import DCH.Hull.ChartEpochTicketShortHits
import Mathlib.Tactic

/-! Execute an insertion with no restriction on the rank as long as the current live set is small and the two sentinel endpoints are resident. -/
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

set_option maxRecDepth 4096 in
theorem Marked.add_short {src₀ dst₀ : Shape j} (rates : Rates) (old : Marked a s h c f A src₀)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p)
    (paired : PairedRoot a.data.idx) (few : a.data.live.card+1<2*rankBudget j)
    (carry : Carries a p big room fresh src₀ dst₀) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    ∃t k d g n B,nextAdd.Runs s t n
        (c.space h f+growthRoom j plan.primary clock lines+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Marked b t k d g B dst₀ ∧ PairedRoot b.data.idx ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+334*plan.primary+38+7*lines ∧
      n+rates.fullCredit b (d.potential g b.data.idx)≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.addRate hs*(j+1) := by
  obtain ⟨hits,pair⟩ := short_add a p big room fresh few paired
  obtain ⟨t,k,d,g,n,B,run,out,apart,active,rest⟩ :=
    old.add_covered rates eq dis p big room fresh arg hits carry
  exact ⟨t,k,d,g,n,B,run,out,apart,active,pair,rest⟩

set_option maxRecDepth 4096 in
theorem Serving.add_short (rates : Rates) (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p)
    (paired : PairedRoot a.data.idx) (few : a.data.live.card+1<2*rankBudget j) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    ∃t k d g n B,nextAdd.Runs s t n
        (c.space h f+growthRoom j plan.primary clock lines+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g B ∧ PairedRoot b.data.idx ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+334*plan.primary+38+7*lines ∧
      n+rates.fullCredit b (d.potential g b.data.idx)≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.addRate hs*(j+1) :=
  by
  obtain ⟨t,k,d,g,n,B,run,out,apart,active,rest⟩ :=
    old.marked.add_short rates eq dis p big room fresh arg paired few (carries_any a p big room fresh)
  exact ⟨t,k,d,g,n,B,run,out,apart,active.serving,rest⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
