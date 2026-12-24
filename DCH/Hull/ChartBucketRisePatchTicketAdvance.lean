module

public import DCH.Hull.ChartBucketRisePatchTicketPending
import Mathlib.Tactic

/-! Reattach the framed endpoint and all the register and primary invariants after one physical publication. -/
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


theorem prepared
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (editor : Endpoint c f s.heap (rest ∪ frame) idx fb q (s.extra (operand 105 2))) :
    Prepared a idx cs s (own ∪ rest) c f A (Shared own q keep) := by
  have eq := masked_frame old.heap old.dis
  have wide := Buckets.LeafPage.lift_archive old.archive (retain own rest)
  have more := editor.payload
  rw [eq] at more
  exact ⟨old.registry,old.root,_,_,old.cut,wide,Buckets.Split.Log.extended old.stable (retain own rest),
    old.commands.more more⟩

set_option maxRecDepth 4096 in
theorem advance {loaded : Work 105}
    (old : Pending a idx (.publish ids rs::cs) s own rest frame c f A q fb keep)
    (shift : Registered bank a idx cs ⟨loaded.extra,own ∪ rest⟩ c f A (Shared own q keep))
    (tail : ReadyQueue c q fb (t.extra (bank.saved 19)) cs)
    (regs : Preserved loaded t)
    (degree_ : t.extra (degreeLane 105)=s.extra (degreeLane 105))
    (start : loaded.heap=s.heap)
    (done : IP N M c post idx q (rest ∪ frame) fb ids a.book.tag rs f g e
        (localStore (launch loaded)) (localStore t) n) :
    let d := atExtra post e
    let out := (one a idx (.publish ids rs)).ret.data
    ∃next,Pending a out cs t next rest frame d g (snapshot d g next fb) q fb keep ∧
      Endpoint d g t.heap (rest ∪ frame) out fb q (t.extra (operand 105 2)) ∧
      Movement c d f g (own ∪ rest) (next ∪ rest) own next q := by
  obtain ⟨eq,apart⟩ := extracted done.edit.keep
  let next := mask t.heap (rest ∪ frame).keys
  have separate := ((Finmap.disjoint_union_right ..).mp old.dis).1
  have free := ((Finmap.disjoint_union_right ..).mp apart).1
  have update := movement rfl separate (start.trans old.heap) old.read eq rfl free done rfl
    (fun _ hi => line_live old.archive.index hi)
  have names := shift.naming
  have final := JournalAdapter.project a (done.resume.point.trans names.2.1)
    (done.resume.tag.trans names.1) (done.resume.exponent.trans names.2.2) idx ids rs
  have edit := done.edit
  rw [final] at edit
  have wider := Buckets.LeafPage.lift_archive edit.archive (retain next rest)
  have nextReg := register shift regs update old.cut rfl old.small rfl free wider.index
  exact ⟨next,⟨eq,apart,old.ext,nextReg,rfl,Finset.Subset.refl _,edit.archive,edit.stable,
    fun _ _ rd => Buckets.PairPage.mask_keep _ _ _ _ (edit.payload _ _ rd),
    tail.retag update.same,done.root_,degree_.trans old.degree_,.resume edit⟩,edit,update⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
