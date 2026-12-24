module

public import DCH.Hull.ChartBucketRisePatchTicketRetag
import Mathlib.Tactic

/-! A named tree determines the named key at every child, including the versions whose payloads are page addresses. These facts justify reusing every comparison on ticket registration. -/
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

open Buckets.Seek.Up (Table Located Entry)
open Buckets.Seek.Up.Flat.Rise.ChildEdit (Reserved Writable)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Zoning Standing StoredTree zone zoneSet outsideZones)
open Buckets.PairPage (Seat Child)
open NavigationChildren (Cell)

variable {u : Child} {p' : Cell} {y : Entry} {slot_ : ℕ→ℕ} {v : Rows 6}
  {ids_ : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ} {src_ : Rows 6}

open Buckets.Seek.Up.Carry (Tier Element namedStore)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor
open NavigationBuildMachine (Bounds)
open Sentinels.Symbolic.RecordKeys (Page Item)
variable {height : ℕ} {node : Tier (height+1)} {page : ℕ→ℕ}
  {α β γ : Type} {oldTag newTag : Point→ℕ} {g₀ g₁ : α→β} {data : α→γ}
  {pg : Sentinels.Symbolic.Page α} {e₀ : Item γ}
local notation "Named" => Sentinels.Symbolic.RecordKeys.Store.named


theorem page_congr
    (same : Page.named oldTag g₀ pg=Page.named newTag g₁ pg) :
    Page.named oldTag data pg=Page.named newTag data pg ∧
      ∀e∈pg.items,g₀ e.data=g₁ e.data := by
  induction pg with
  | tip e =>
    rw [Page.named,Page.named,Page.tip.injEq,Item.named,Item.named,Item.mk.injEq] at same
    rw [Page.named,Page.named,Item.named,Item.named,same.2.1,same.2.2]
    exact ⟨rfl,fun _ hit => (List.mem_singleton.mp hit).symm ▸ same.1⟩
  | fork lo hi a b l r il ir =>
    rw [Page.named,Page.named,Page.fork.injEq] at same
    obtain ⟨lo_,hi_,a_,b_,left,right⟩ := same
    rw [Page.named,Page.named,lo_,hi_,a_,b_,(il left).1,(ir right).1]
    refine ⟨rfl,?_⟩
    intro e he
    rw [Sentinels.Symbolic.Page.items,List.mem_append] at he
    exact he.elim ((il left).2 e) ((ir right).2 e)

theorem page_valid
    (hit : e₀∈PageCollectMachine.items (Page.named newTag data pg)) :
    (∀z∈e₀.lo.origin,z.Valid newTag) ∧ ∀z∈e₀.hi.origin,z.Valid newTag := by
  induction pg with
  | tip e =>
    rw [Page.named,PageCollectMachine.items,List.mem_singleton] at hit
    subst e₀
    exact ⟨Key.named_valid newTag e.lo,Key.named_valid newTag e.hi⟩
  | fork _ _ _ _ _ _ il ir =>
    rw [Page.named,PageCollectMachine.items,List.mem_append] at hit
    exact hit.elim il ir

def Agrees (c d : Config) (n : ℕ) (t : Tier n) :=
  treeNamed c.tag n t=treeNamed d.tag n t

theorem Agrees.store (same : Agrees c d (height+1) node) :
    Named c.tag (treeNamed c.tag height) node.2=Named d.tag (treeNamed d.tag height) node.2 :=
  congrArg (fun t : Sentinels.Symbolic.RecordKeys.Tree (height+1) => t.2) same

theorem Agrees.children (same : Agrees c d (height+1) node) :
    ∀e∈node.2.dir.items,Agrees c d height e.data :=
  (page_congr (data:=id) (show Page.named c.tag (treeNamed c.tag height) node.2.dir=
      Page.named d.tag (treeNamed d.tag height) node.2.dir from
    congrArg (fun x => x.dir) same.store)).2

theorem Agrees.locations (same : Agrees c d (height+1) node) (page : ℕ→ℕ) :
    namedStore c page height node=namedStore d page height node := by
  have eq := (page_congr (data:=Buckets.Seek.Up.Carry.location page height)
    (show Page.named c.tag (treeNamed c.tag height) node.2.dir=
      Page.named d.tag (treeNamed d.tag height) node.2.dir from
      congrArg (fun x => x.dir) same.store)).1
  unfold namedStore
  rw [Sentinels.Symbolic.RecordKeys.Store.named,Sentinels.Symbolic.RecordKeys.Store.named,eq]

theorem named_root {t : Tier n} (keys : SameKeys c d idx) (root : idx.tree.root=.live n t) :
    Agrees c d n t := by
  have eq := keys.root
  rw [root,Root.named,Root.named,Root.live.injEq] at eq
  exact eq_of_heq eq.2

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
