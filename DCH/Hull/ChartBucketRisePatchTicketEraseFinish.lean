module

public import DCH.Hull.ChartBucketRisePatchTicketEraseScope
import Mathlib.Tactic

/-! Recover the caller partition and the same editor interface after erasing a line, preserving the disjoint request tail. -/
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


theorem Pending.eraseFinish
    (old : Pending a idx (.erase l::cs) s own rest frame c f A q fb keep)
    (fresh : t.heap=k ∪ frame) (dis : k.Disjoint frame)
    (step : c.step (own ∪ rest) k f g (Buckets.discard c idx l).db)
    (reg : Registered bank a (Buckets.discard c idx l) cs ⟨t.extra,k⟩ c g A (Shared own q keep))
    (reason : idx.db.links.canonical.owner l=none ∨
      ∀u,¬(Buckets.discard c idx l).db.links.dirty u)
    (tail : ReadyQueue c q fb (t.extra (bank.saved 19)) cs)
    (root : t.extra (operand 105 1)=s.extra (operand 105 1))
    (degree_ : t.extra (degreeLane 105)=s.extra (degreeLane 105))
    (nav : t.extra (operand 105 2)=s.extra (operand 105 2))
    (paid : n+c.assets g≤c.assets f+roomCost f c.page true (idx.db.links.actual.owner l)+198) :
    ∃next,k=next ∪ rest ∧ Pending a (Buckets.discard c idx l) cs t next rest frame c g A q fb keep ∧
      n+c.potential g (Buckets.discard c idx l)≤c.potential f idx+charge j+198 := by
  have apart : own.Disjoint rest := ((Finmap.disjoint_union_right ..).mp old.dis).1
  have kept : Preserves rest k := by
    intro i v rd
    exact (step.foreign old.archive.index.joint.live rfl apart i (Finmap.mem_of_lookup_eq_some rd)).1.trans rd
  obtain ⟨next,join,split_⟩ := Buckets.First.extract kept
  have local_ := step.restrict old.archive.index.joint.live rfl apart join split_
  obtain ⟨after_,_,less⟩ := old.archive.discard reason local_
  obtain ⟨archive,hold⟩ := widen after_
  have eq : t.heap=next ∪ (rest ∪ frame) := by rw [fresh,join,Finmap.union_assoc]
  have free : next.Disjoint (rest ∪ frame) := (Finmap.disjoint_union_right ..).mpr
    ⟨split_,((Finmap.disjoint_union_left ..).mp (join ▸ dis : (next ∪ rest).Disjoint frame)).1⟩
  rw [join] at reg
  have cost := (old.allow l).2
  refine ⟨next,join,⟨eq,free,old.ext,shrink_registered reg local_,old.cut,?_,archive,?_,?_,tail,
    root.trans old.root,degree_.trans old.degree_,old.eraseEditor local_ reason eq free nav⟩,?_⟩
  · rw [frozen,mask_keys,local_.frame.keys]
    have small := old.small
    rw [frozen,mask_keys] at small
    exact small
  · rw [nav];exact Buckets.Split.stable old.stable local_ rfl
  · exact fun _ _ rd => archive.reads _ _ (hold _ _ (old.static _ _ rd))
  · have bound := Nat.mul_le_mul_left c.price less
    dsimp only [Buckets.Config.potential]
    omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
