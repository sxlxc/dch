module

public import DCH.Hull.ChartEpochTicketBudget
import Mathlib.Tactic

/-! The actual insertion program, through every promotion and the terminating test, whenever the required endpoints are resident. No bound on the number of ranks, reports or failed transfers is assumed. -/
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

def growthRoom (j front clock lines : ℕ) :=
  334*front+38+residentRoom j lines clock

set_option maxRecDepth 4096 in
theorem Marked.add_covered {src₀ dst₀ : Shape j} (rates : Rates) (old : Marked a s h c f A src₀)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p)
    (hits : Covered (a.add p big room fresh).ret a.data.idx
      (emitAdd a p big room fresh).journal.ret)
    (carry : Carries a p big room fresh src₀ dst₀) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    ∃t k d g n B,nextAdd.Runs s t n
        (c.space h f+growthRoom j plan.primary clock lines+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Marked b t k d g B dst₀ ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+334*plan.primary+38+7*lines ∧
      n+rates.fullCredit b (d.potential g b.data.idx)≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.addRate hs*(j+1) := by
  let b := (a.add p big room fresh).ret
  let plan := emitAdd a p big room fresh
  obtain ⟨r,after,d,go,heap,sep,entry,cmds,index,growth,potential⟩ :=
    old.begin_add eq dis p big room fresh arg carry
  obtain ⟨B,fb,isolated⟩ := isolate cmds index
  obtain ⟨tag,point,level⟩ := entry.registry.naming
  obtain ⟨fee,n,ready⟩ := (Receipts.add a p big room fresh).resident
    (Publications.add a p big room fresh) hits tag
  obtain ⟨rfl,rfl⟩ := ready.posted point tag level
  have last : b.data.idx=(batch b a.data.idx plan.journal.ret).ret.data :=
    (add_exact a p big room fresh).index
  obtain ⟨t,k,post,g,w,run,out,apart,active,stored,stop,layer_,space,paid⟩ :=
    isolated.complete_with rates.renew_eq heap sep entry.root big ready last
  have full := Routine.seq_runs (port 0) go run
  have size := old.serving.room eq
  rw [potential] at paid
  refine ⟨t,k,post,g,_,B,full.mono le_rfl ?_,out,apart,⟨stored,active.root,active.index⟩,stop,layer_,?_,
    rates.insertion a p big room fresh _ _ _ paid⟩
  · unfold growthRoom
    omega
  · omega

set_option maxRecDepth 4096 in
theorem Serving.add_covered (rates : Rates) (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p)
    (hits : Covered (a.add p big room fresh).ret a.data.idx
      (emitAdd a p big room fresh).journal.ret) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    ∃t k d g n B,nextAdd.Runs s t n
        (c.space h f+growthRoom j plan.primary clock lines+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g B ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+334*plan.primary+38+7*lines ∧
      n+rates.fullCredit b (d.potential g b.data.idx)≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.addRate hs*(j+1) :=
  by
  obtain ⟨t,k,d,g,n,B,run,out,apart,active,rest⟩ :=
    old.marked.add_covered rates eq dis p big room fresh arg hits (carries_any a p big room fresh)
  exact ⟨t,k,d,g,n,B,run,out,apart,active.serving,rest⟩

end Terminal


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
