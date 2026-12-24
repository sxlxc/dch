module

public import DCH.Hull.ChartBucketRisePatchSourceErase
import Mathlib.Tactic

/-! Restrict a resident edit to the chart. The primary and the current input remain readable outside it. -/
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


theorem Pending.allow (old : Pending a idx cs s own rest frame c f A q fb keep) (l : ℕ) :
    let dest := idx.db.links.actual.owner l
    roomPeak f c.page dest≤reserve j ∧ roomCost f c.page true dest≤charge j := by
  cases old.editor with
  | resume edit => exact (prepared old edit).allow l
  | initial heap dis arc empty initial blank =>
    dsimp only
    cases hit : idx.db.links.actual.owner l with
    | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | some u =>
      have active : c.active u := old.archive.index.joint.registry.room .actual l u hit
      have live := old.archive.index.joint.allocated _ active
      simp [blank] at live

theorem Pending.static (old : Pending a idx cs s own rest frame c f A q fb keep) :
    Preserves q (frozen c f own) := by
  have eq := masked_frame old.heap old.dis
  cases old.editor with
  | resume edit => rw [←eq];exact edit.payload
  | initial heap dis arc =>
    have same := (masked_frame heap dis).symm.trans eq
    rw [same] at arc
    exact (widen arc).2

theorem shrink_registered
    (prior : Registered bank a out cs ⟨t.extra,next ∪ rest⟩ c g A (Shared own q keep))
    (step : c.step own next f g out.db) :
    Registered bank a out cs ⟨t.extra,next ∪ rest⟩ c g A (Shared next q keep) := by
  obtain ⟨v,addr,td,dir,table,names,x,w,H,mate,fb_,book,owner,tracked,lay,off,contacts,
    sep,fixed,saved,tail⟩ := prior.queue
  refine ⟨prior.joint,prior.align,prior.valid,prior.distinct,v,addr,td,dir,table,names,x,w,H,mate,fb_,
    book,owner,tracked,lay,off,contacts,sep,fixed,⟨saved.1,?_⟩,tail⟩
  intro i hi inside
  have mem : i∈next.keys \ c.area g := Finset.mem_sdiff.mpr ⟨inside,sep _ (.inl hi)⟩
  rw [step.frame.keys] at mem
  exact saved.2 i hi (Finset.mem_sdiff.mp mem).1

theorem Pending.eraseEditor (old : Pending a idx cs s own rest frame c f A q fb keep)
    (step : c.step own next f g (Buckets.discard c idx l).db)
    (reason : idx.db.links.canonical.owner l=none ∨
      ∀u,¬(Buckets.discard c idx l).db.links.dirty u)
    (end_ : t.heap=next ∪ (rest ∪ frame))
    (fresh : next.Disjoint (rest ∪ frame))
    (nav : t.extra (operand 105 2)=s.extra (operand 105 2)) :
    Available c g t.heap (rest ∪ frame) (Buckets.discard c idx l) fb q (t.extra (operand 105 2)) := by
  have eq := masked_frame old.heap old.dis
  rw [nav]
  cases old.editor with
  | resume edit =>
    refine .resume (edit.discard ?_ reason ?_)
    · rw [eq,masked_frame end_ fresh];exact step
    · rw [end_];exact Buckets.First.recover fresh
  | initial start_ dis arc empty initial blank =>
    have same := (masked_frame start_ dis).symm.trans eq
    rw [same] at arc
    exact .initial end_ fresh (arc.discard reason step).1 empty initial blank

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
