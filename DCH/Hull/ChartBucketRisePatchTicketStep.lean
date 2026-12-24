module

public import DCH.Hull.ChartBucketRisePatchTicketAdvance
import Mathlib.Tactic

/-! A costed journal step from actual queue rows, through either root branch, back into the same registered invariant. -/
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


set_option maxRecDepth 4096 in
theorem Pending.step
    (old : Pending a idx (Sentinels.Symbolic.Call.publish ids rs::cs) s own rest frame c f A q fb keep)
    (onSplit : Local) (flag : (driver onSplit).Guard s)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (legal : Buckets.Stream.Legal c idx ids a.book.tag rs)
    (fits : Accepts c idx rs) :
    let G := driver onSplit
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let out := one a idx cmd
    let peak := capacity c idx (rest ∪ frame) s.size ids rs
    ∃i row t post g e n next,
      let fee := amount N M c idx rs n+6
      let d := atExtra post e
      s.extra G.cursor=.ptr i ∧ (own ∪ rest).lookup i=some row ∧ row 1=.nil ∧
      (G.callee cmd).Runs (G.loaded s i row) t fee peak ∧
      (Routine.seq (port 0) (G.fetch.code (port 0)) G.dispatch).Runs s t (fee+14) peak ∧
      Preserved (G.loaded s i row) t ∧
      IP N M c post idx q (rest ∪ frame) fb ids a.book.tag rs f g e
        (localStore (launch (G.loaded s i row))) (localStore t) n ∧
      Pending a out.ret.data cs t next rest frame d g (snapshot d g next fb) q fb keep ∧
      Endpoint d g t.heap (rest ∪ frame) out.ret.data fb q (t.extra (operand 105 2)) ∧
      Movement c d f g (own ∪ rest) (next ∪ rest) own next q ∧
      Layer mutableBase j out.ret.data a.book.tag (Arena.project next) post.root ∧
      fee+14+d.potential g out.ret.data≤c.potential f idx+allowance M post idx ids a.book.tag rs+
        (JournalAdapter.InPlace.multiplier N M+15)*out.time := by
  let G := driver onSplit
  let cmd := Sentinels.Symbolic.Call.publish ids rs
  obtain ⟨i,r,ptr,rd,args,tail⟩ := old.commands
  have read : (own ∪ rest).lookup i=some r := old.source _ _ rd
  have moved := (old.registry.shift (G:=G) rfl ptr read).1
  have actual : s.heap.lookup i=some r := by rw [old.heap];exact retain _ _ _ _ (old.read _ _ rd)
  obtain ⟨tags,decode,level⟩ := old.registry.naming
  have input : Buckets.Stream.Input c q fb a.book.tag (r 3) rs := by rw [←tags];exact args.2.2
  obtain ⟨t,post,g,e,n,call,start,regs,_,cur,deg,_,done,_,layer,paid⟩ :=
    command_runs limit compareTime a decode tags level onSplit cursor temp.remove s flag old.editor
      large old.root ptr actual args.1 legal args.2.1 input fits old.degree_
  have nextQ : ReadyQueue c q fb (t.extra (bank.saved 19)) cs := by
    change t.extra (bank.saved 19)=r 0 at cur
    rw [cur];exact tail
  obtain ⟨next,remain,edit,update⟩ := advance old moved nextQ regs deg rfl done
  have eq := masked_frame remain.heap remain.dis
  exact ⟨i,r,t,post,g,e,n,next,ptr,read,args.1,call,start,regs,done,remain,edit,update,
    by rw [←eq];exact layer,paid⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
