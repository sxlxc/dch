module

public import DCH.Hull.ChartBucketRisePatchTicketCredit
import Mathlib.Tactic

/-! One fitting nonempty insertion from a live chart, including ticket lookup, primary carry, every publication in the resulting journal and the return to the caller. The endpoint budget replaces the requirement that all searches be hits. -/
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


def add := Routine.seq (port 0) (handoff wires.add bank.insert) finish

private theorem pad {x y z p : ℕ} (paid : x+y≤z+8) : x+y≤z+48*(p+1)+13 := by omega

set_option maxRecDepth 4096 in
theorem Stored.add_with {src₀ dst₀ : Shape j}
    (old : Stored a s own rest frame c f A q fb (BlockImage.satisfies src₀))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p) (flat : a.data.idx.tree.root=.live 1 z)
    (space : z.2.arity+2*births (emitAdd a p big room fresh).journal.ret≤2*degree j)
    (carry : Carries a p big room fresh src₀ dst₀) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃t next tail d g B src_ time,
      add.Runs s t time (s.size+time) ∧
      t.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b t next tail frame d g B src_ fb (BlockImage.satisfies dst₀) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      (∃y : Parent,b.data.idx.tree.root=.live 1 y ∧ y.2.arity≤z.2.arity+2*births plan.journal.ret) ∧
      time+credit N M b (d.potential g b.data.idx)≤
        credit N M a (c.potential f a.data.idx)+insertRate hs N M*(j+1) := by
  let b := (a.add p big room fresh).ret
  let plan := emitAdd a p big room fresh
  obtain ⟨r,after,d,B,go,heap,sep,buf,update,lines,keys,ports,deg⟩ :=
    old.begin_add p big room fresh arg carry
  obtain ⟨tail,_,entry⟩ :=
    old.resume buf update lines keys (by rw [flat];simp) heap sep (ports 1) (ports 2) deg
  obtain ⟨ok,final⟩ := entry.accepted big (Receipts.add a p big room fresh)
    (Publications.add a p big room fresh) flat space
  have last : b.data.idx=(batch b a.data.idx plan.journal.ret).ret.data :=
    (add_exact a p big room fresh).index
  obtain ⟨t,next,post,g,B',w,run,out,apart,done,layer_,_,paid⟩ :=
    entry.finish_runs limit compareTime big ok last
  have full := Routine.seq_runs (port 0) go run
  obtain ⟨tag,decode,exp⟩ := buf.reg.naming
  rw [additional_posted _ _ decode tag exp,same_potential update] at paid
  rw [←last] at final
  exact ⟨t,next,tail,post,g,B',_,_,full.peak_by_time,out,apart,done,layer_,final,
    insertion_charge N M a p big room fresh _ _ _ (pad paid)⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
