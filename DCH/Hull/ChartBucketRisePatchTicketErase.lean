module

public import DCH.Hull.ChartBucketRisePatchTicketEraseFinish
import Mathlib.Tactic

/-! Execute an erasure with the same charged driver used by publications, including the preserved chart degree and navigation registers. -/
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
theorem Pending.erase
    (old : Pending a idx (.erase l::cs) s own rest frame c f A q fb keep)
    (onSplit : Local)
    (reason : idx.db.links.canonical.owner l=none ∨
      ∀u,¬(one a idx (.erase l)).ret.data.db.links.dirty u) :
    let G := driver onSplit
    let cmd := Sentinels.Symbolic.Call.erase l
    let out := (one a idx cmd).ret.data
    ∃i row t g n next,
      s.extra G.cursor=.ptr i ∧ (own ∪ rest).lookup i=some row ∧
      decide (row 1=.nil)=Driver.kind cmd ∧
      (G.callee cmd).Runs (G.loaded s i row) t n (s.size+reserve j) ∧
      Pending a out cs t next rest frame c g A q fb keep ∧
      c.step (own ∪ rest) (next ∪ rest) f g out.db ∧
      n+c.potential g out≤c.potential f idx+charge j+198 := by
  let G := driver onSplit
  obtain ⟨i,r,ptr,rd,args,tail⟩ := old.commands
  have read := old.source _ _ rd
  have shifted := (old.registry.shift (G:=G) rfl ptr read).1
  obtain ⟨heap,regs,_,_,_,arg,_⟩ := G.loaded_ports s i r
  have same : s.heap=(own ∪ rest) ∪ frame := by rw [Finmap.union_assoc];exact old.heap
  obtain ⟨t,k,g,n,go,post,dis,fixed,remaining,edit,_,paid⟩ :=
    shifted.remove temp (heap.trans same) old.external args.2.2.2 (arg.trans args.2.1)
  have outside (x) : temp.work x≠G.cursor := temp.ranks _ _
  have cur : t.extra (bank.saved 19)=r 0 := by
    change t.extra G.cursor=_
    rw [fixed G.cursor outside,regs,Function.update_self]
  have nextQ : ReadyQueue c q fb (t.extra (bank.saved 19)) cs := by rw [cur];exact tail
  have degrees : t.extra (degreeLane 105)=s.extra (degreeLane 105) := by
    have off (x : Fin 39) : temp.work x≠degreeLane 105 :=
      (JournalAdapter.InPlace.away (Fin.castAdd 66 x)).symm
    rw [fixed _ off,regs];exact Function.update_of_ne (JournalAdapter.InPlace.away cursor) ..
  have ports (j : Fin 7) : t.extra (operand 105 j)=s.extra (operand 105 j) := by
    have off (x : Fin 39) : temp.work x≠operand 105 j :=
      (JournalAdapter.separated j (Fin.castAdd 66 x)).symm
    rw [fixed _ off,regs];exact Function.update_of_ne (JournalAdapter.separated j cursor) ..
  have project : (one a idx (.erase l)).ret.data=Buckets.discard c idx l := by
    rw [Buckets.discard,old.registry.naming.2.1];rfl
  rw [project] at remaining edit reason
  obtain ⟨after_,eq,done,bound⟩ := old.eraseFinish post dis edit remaining reason nextQ
    (ports 1) degrees (ports 2) paid
  rw [eq] at edit
  have peak := (old.allow l).1
  refine ⟨i,r,t,g,n,after_,ptr,read,by simp [args.1,Driver.kind],
    go.mono le_rfl (Nat.add_le_add_left peak _),?_,?_,?_⟩
  · rw [project];exact done
  · rw [project];exact edit
  · rw [project];exact bound

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
