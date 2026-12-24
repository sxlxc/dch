module

public import DCH.Hull.ChartEpochTicketStampBegin
import Mathlib.Tactic

/-! Drain the queue while retaining the current forest and its physical membership marks. -/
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
variable {past target : Archived rep j}

def firstStamped := Routine.seq (port 0) (handoff wires.add bank.insertStamped) establish

def nextStamped := Routine.seq (port 0) (handoff wires.add bank.insertStamped) finish

set_option maxRecDepth 4096 in
theorem Cold.stamp_insert (hs : Merger.Spec ops rep φ C) (cold : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p)
    (room fresh) (promote : ArchiveStep (startState hs j) p big room fresh
      (original (startState hs j)) target) :
      let a := startState hs j
      let b := (a.add p big room fresh).ret
      let front := (emitAdd a p big room fresh).primary
      let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
      ∃t k d g n B,firstStamped.Runs s t n (s.size+initialSpace j front clock) ∧
        t.heap=k ∪ s.heap ∧ k.Disjoint s.heap ∧
        Stamped b t k d g B target ∧
        t.extra machine.cursor=.nil ∧ t.extra (operand 105 1)=d.root ∧
        Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
        Editable d k g b.data.idx (t.extra (operand 105 2)) B 2 ∧
        b.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) ∧
        d.space k g≤7*initialSpace j front clock ∧
        n+d.potential g b.data.idx ≤ initialPrice j front clock+15 := by
  let a := startState hs j
  obtain ⟨r,h,c,_,begin_,heap,dis,old,cmds,_,blank,nil_,sideNil,size,zero⟩ :=
    cold.begin_stamped hs p big arg room fresh promote
  let b := (a.add p big room fresh).ret
  have journal := seed_journal hs p big room fresh
  rw [journal] at old cmds
  obtain ⟨_,_,isolated⟩ := seed_isolated cmds blank nil_ sideNil
  have final : b.data.idx=(one b emptyIndex (.publish [] [singletonReport p])).ret.data := by
    have id := (add_exact a p big room fresh).index
    unfold Journal.publish at id
    rw [journal] at id
    exact id
  have history := add_entry (pre:=[]) (ids:=[]) (rs:=[singletonReport p]) (tail:=[]) a p big room fresh journal
  have ok := old.seed_legal history
  have names := old.registry.naming
  have pair : b.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) := by
    rw [final,←JournalAdapter.project b names.2.1 names.1 names.2.2,
      ←Buckets.Stream.actual_eq,Buckets.Payload.tree,Buckets.First.inserted_eq rfl ok]
  have enough : 2*[singletonReport p].length≤2*degree j :=
    Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
  have capacity := seed_space old blank size
  obtain ⟨t,k,d,post,g,n,B,run,out,apart,active,stored,stop,root,layer_,edit,_,space,level,ready,paid⟩ :=
    isolated.bootstrap_with heap dis big rfl blank ok enough final
  rw [seed_allowance ready,level,zero] at paid
  have full := Routine.seq_runs (port 0) begin_ run
  refine ⟨t,k,d,g,_,B,full.mono le_rfl ?_,out,apart,⟨stored,active.root,active.index⟩,stop,root,layer_,edit,pair,
    space.trans (Nat.mul_le_mul_left _ capacity),?_⟩
  · change max (s.size+_+38) (_+s.size)≤_
    unfold initialSpace at *
    omega
  · unfold initialPrice
    omega

private theorem shifted {front w reserve total : ℕ}
    (free : front+1591+1+w+reserve≤total) : front+1606+1+w+reserve≤total+15 := by omega

set_option maxRecDepth 4096 in
theorem Stamped.add_covered (rates : Rates) (old : Stamped a s h c f A past)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p)
    (hits : Covered (a.add p big room fresh).ret a.data.idx
      (emitAdd a p big room fresh).journal.ret)
    (promote : ArchiveStep a p big room fresh past target) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let lines := (plan.journal.ret.map visits).sum
    let clock := (batch b a.data.idx plan.journal.ret).time
    ∃t k d g n B,nextStamped.Runs s t n
        (c.space h f+growthRoom j plan.primary clock lines+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Stamped b t k d g B target ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+334*plan.primary+38+7*lines ∧
      n+rates.fullCredit b (d.potential g b.data.idx)≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.addRate hs*(j+1)+15 := by
  let b := (a.add p big room fresh).ret
  let plan := emitAdd a p big room fresh
  obtain ⟨r,after,d,go,heap,sep,entry,cmds,index,growth,potential⟩ :=
    old.begin_add eq dis p big room fresh arg promote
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
    ?_⟩
  · unfold growthRoom
    omega
  · omega
  exact shifted (rates.insertion a p big room fresh _ _ _ paid)


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
