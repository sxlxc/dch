module

public import DCH.Hull.ChartBucketRisePatchTicketRegister
import Mathlib.Tactic

/-! The journal cursor, protected queue and executable endpoint editor all use the same partition of the caller's heap. -/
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


def driver (onSplit : Local) := JournalAdapter.InPlace.Unified.machine onSplit cursor temp.remove

theorem driver_cursor (onSplit : Local) : (driver onSplit).cursor=bank.saved 19 := rfl

structure Pending (a : State hs baseHeap j) (idx : Buckets.Epoch) (cs : List SCall)
    (s : Work 105) (own rest frame : Rows 6) (c : Config) (f : Fleet)
    (A : ArchiveRows) (q : Rows 6) (fb : FallbackRow) (keep : BlockImage j → Prop) : Prop where
  heap : s.heap=own ∪ (rest ∪ frame)
  dis : own.Disjoint (rest ∪ frame)
  ext : rest.Disjoint frame
  registry : Registered bank a idx cs ⟨s.extra,own ∪ rest⟩ c f A (Shared own q keep)
  cut : A.fallback=some fb
  small : (frozen c f own).keys ⊆ A.rows.keys
  archive : Archive c own f idx (frozen c f own) fb
  stable : Buckets.Stream.Stable c own f idx fb (s.extra (operand 105 2))
  read : Preserves q own
  commands : ReadyQueue c q fb (s.extra (bank.saved 19)) cs
  root : s.extra (operand 105 1)=c.root
  degree_ : s.extra (degreeLane 105)=.scalar ((degree j:ℕ):ℝ)
  editor : Available c f s.heap (rest ∪ frame) idx fb q (s.extra (operand 105 2))

theorem Pending.move (old : Pending a idx cs s own rest frame c f A q fb keep)
    (heap : t.heap=s.heap) (regs : t.extra=s.extra) :
    Pending a idx cs t own rest frame c f A q fb keep := by
  refine ⟨heap.trans old.heap,old.dis,old.ext,?_,old.cut,old.small,old.archive,?_,old.read,?_,?_,?_,?_⟩
  · rw [regs];exact old.registry
  · rw [regs];exact old.stable
  · rw [regs];exact old.commands
  · rw [regs];exact old.root
  · rw [regs];exact old.degree_
  · rw [heap,regs];exact old.editor

theorem Pending.source (old : Pending a idx cs s own rest frame c f A q fb keep) :
    Preserves q (own ∪ rest) := fun _ _ rd => retain _ _ _ _ (old.read _ _ rd)

theorem Pending.external (old : Pending a idx cs s own rest frame c f A q fb keep) :
    (own ∪ rest).Disjoint frame := (Finmap.disjoint_union_left ..).mpr
      ⟨((Finmap.disjoint_union_right ..).mp old.dis).2,old.ext⟩

theorem cold_register
    (old : Registered bank a idx cs ⟨s.extra,own ∪ rest⟩ c f A keep) :
    Registered bank a idx cs ⟨s.extra,own ∪ rest⟩ c f A (Shared own (frozen c f own) keep) := by
  obtain ⟨v,addr,td,dir,table,names,x,w,H,mate,fb_,book,owner,tracked,lay,off,contacts,
    sep,fixed,saved,tail⟩ := old.queue
  refine ⟨old.joint,old.align,old.valid,old.distinct,v,addr,td,dir,table,names,x,w,H,mate,fb_,book,
    owner,tracked,lay,off,contacts,sep,fixed,⟨saved,?_⟩,tail⟩
  intro i hi inside
  rw [frozen,mask_keys]
  exact Finset.mem_sdiff.mpr ⟨inside,sep _ (.inl hi)⟩

theorem cold (old : Isolated a idx cs s h c f A fb keep)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (empty : idx.tree.root=.empty) (zero : idx.tree.fresh=0) (blank : c.pages=∅)
    (root : s.extra (operand 105 1)=c.root)
    (degrees : s.extra (degreeLane 105)=.scalar ((degree j:ℕ):ℝ)) :
    ∃own rest,h=own ∪ rest ∧ Pending a idx cs s own rest frame c f A (frozen c f own) fb keep := by
  obtain ⟨reg,cut,own,rest,rfl,sep,arc,small,stable,queue⟩ := old
  have pieces := (Finmap.disjoint_union_left ..).mp dis
  have apart := (Finmap.disjoint_union_right ..).mpr ⟨sep,pieces.1⟩
  rw [Finmap.union_assoc] at eq
  exact ⟨own,rest,rfl,eq,apart,pieces.2,cold_register reg,cut,small,arc,stable,arc.reads,queue,root,degrees,
    .initial eq apart arc empty zero blank⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
