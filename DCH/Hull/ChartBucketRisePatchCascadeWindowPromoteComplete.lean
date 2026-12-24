module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromoteCharge
import Mathlib.Tactic

/-! Create or extend the marked editor through the same hierarchy and secondary-update command paths. -/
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


def createWindow := Routine.seq (port 0) (handoff wires.add bank.insertWindow) openEditor
set_option maxRecDepth 4096 in
theorem create_window (hs : Merger.Spec ops rep φ C) (cold_ : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p)
    (room fresh)
    (carry : ArchiveStep (startState hs j) p big room fresh (original (startState hs j)) target) :
      let a := startState hs j
      let b := (a.add p big room fresh).ret
      let front := (emitAdd a p big room fresh).primary
      let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
      ∃t next rest d g B q fb n,
        createWindow.Runs s t n (s.size+n) ∧
        t.heap=(next ∪ rest) ∪ s.heap ∧ (next ∪ rest).Disjoint s.heap ∧
        Stored b t next rest s.heap d g B q fb (Stamped b target) ∧
        Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ rest)) d.root ∧
        b.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) ∧
        n+d.potential g b.data.idx ≤ windowFirstCharge j front clock := by
  let a := startState hs j
  obtain ⟨r,h,c,_,begin_,heap,dis,old,cmds,_,blank,nil_,sideNil,_,zero⟩ :=
    begin_window_seed hs cold_ p big arg room fresh carry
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

  obtain ⟨t,next,rest,d,g,B,q,n,run,out,apart,done,layer_,pair,paid⟩ :=
    seedEditor_runs isolated heap dis blank zero old.root ok rfl rfl big final
  have full := Routine.seq_runs (port 0) begin_ run
  refine ⟨t,next,rest,d,g,B,q,_,_,full.peak_by_time,out,apart,done,layer_,pair,?_⟩
  unfold windowFirstCharge;omega



def windowAppend := Routine.seq (port 0)
  (RegisterMap.program (handoff wires.add bank.insertWindow) mapped) cascadeFinish

set_option maxRecDepth 4096 in
theorem Stored.window_append
    (old : Stored a (narrow wide) own rest frame c f A q fb (Stamped a past))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument (narrow wide) p) (live : a.data.idx.tree.root≠.empty)
    (carry : ArchiveStep a p big room fresh past target) :
    let b := (a.add p big room fresh).ret
    ∃t next tail d g B src_ time,
      windowAppend.Runs wide t time (wide.size+time) ∧
      t.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b (narrow t) next tail frame d g B src_ fb (Stamped b target) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      time+weighted N M b (cascadeBalance M j d g b.data.idx)≤
        weighted N M a (cascadeBalance M j c f a.data.idx)+priceMultiple M*insertRate hs (cascadeRate N M) M*(j+1) := by
  let b := (a.add p big room fresh).ret
  let plan := emitAdd a p big room fresh
  obtain ⟨r,after,d,B,go,heap,sep,buf,update,lines,keys,ports,deg⟩ :=
    old.begin_window_advance p big room fresh arg carry
  obtain ⟨v,front,rfl⟩ := lift_runs wide go
  obtain ⟨tail,_,entry⟩ :=
    old.resume buf update lines keys live heap sep (ports 1) (ports 2) deg
  have last : b.data.idx=(batch b a.data.idx plan.journal.ret).ret.data :=
    (Journal.add_exact a p big room fresh).index
  obtain ⟨t,next,post,g,B',w,run,out,apart,done,layer_,ready,paid⟩ :=
    entry.cascade_finish limit compareTime big (Receipts.add a p big room fresh) live
      (clean_publications _ _ (Publications.add a p big room fresh)) last
  have full := Routine.seq_runs (port 0) front run
  have eq : cascadeBalance M j d f a.data.idx=cascadeBalance M j c f a.data.idx := by
    unfold cascadeBalance;rw [same_potential update]
  rw [eq] at paid
  have bound := window_insertion N M a p big room fresh _ _ _ paid
  rw [←Nat.mul_assoc (priceMultiple M)] at bound
  refine ⟨t,next,tail,post,g,B',_,_,full.peak_by_time,out,apart,done,layer_,ready,?_⟩
  exact bound

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
