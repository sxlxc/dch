module

public import DCH.Hull.ChartEpochTicketSnapshot
import Mathlib.Tactic

/-! The machine's publication result and checked tree together imply the local representation for the next edit. -/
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

/-- All chart data needed by the next update lies in the resident pages
and the static footprint. The complement can be rewritten by the primary. -/
structure Editable (d : Config) (k : Rows 6) (g : Fleet) (idx : Buckets.Epoch)
    (side : Word) (B : ArchiveRows) (limit : ℕ) : Prop where
  local_ : ∃next q fb,B=snapshot d g next fb ∧ Preserves next k ∧
    Planted d next g idx side q fb limit

variable {limit : ℕ}

theorem Editable.index (ok : Editable d k g idx side B limit) : LocalIndex d k g idx side B := by
  obtain ⟨next,q,fb,rfl,read,z,tab,edit,_⟩ := ok.local_
  exact ⟨next,_,fb,edit.archive,edit.stable,read,by rw [snapshot,frozen,mask_keys],rfl⟩

theorem Editable.global_ (ok : Editable d k g idx side B limit) :
    ∃q fb,Planted d k g idx side q fb limit := by
  obtain ⟨next,q,fb,_,read,z,tab,edit,cache,small⟩ := ok.local_
  exact ⟨q,fb,⟨z,tab,edit.attach read,cache,small⟩⟩

set_option maxRecDepth 4096 in
theorem collect {keep : BlockImage j → Prop}
    (shift : Registered bank a idx cs ⟨s.extra,h⟩ c f B keep)
    (cut : B.fallback=some fb) (arc : Archive c own f idx q fb)
    (localHeap : h=own ∪ rest) (sep : own.Disjoint rest)
    (small : (frozen c f own).keys ⊆ B.rows.keys)
    (before : src.heap=own ∪ (rest ∪ frame)) (dis : rest.Disjoint frame)
    (regs : Preserved s t)
    (done : Feed.Published M c post idx (frozen c f own) (rest ∪ frame) fb ids a.book.tag rs f g e src
      (localStore t) z tab n fee)
    (arity : z.2.arity≤limit) :
    let d := atExtra post e
    let out := (one a idx (.publish ids rs)).ret.data
    ∃k B',t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Registered bank a out cs ⟨t.extra,k⟩ d g B' keep ∧
      Prepared a out cs t k d g B' ∧ Editable d k g out (t.extra (operand 105 2)) B' limit ∧
      Publication c d f g h k := by
  obtain ⟨eq,apart⟩ := extracted done.keep
  let next := mask (localStore t).heap (rest ∪ frame).keys
  let k := next ∪ rest
  have split_ : t.heap=k ∪ frame := by unfold k;rw [Finmap.union_assoc];exact eq
  obtain ⟨free,outside⟩ := (Finmap.disjoint_union_right ..).mp apart
  have remote : k.Disjoint frame := (Finmap.disjoint_union_left ..).mpr ⟨outside,dis⟩
  have localPost := rehome arc done.edit.archive.index done.resume done.edit.payload before eq done.descriptors
  have update := joinResult (k:=k) arc done.edit.archive.index localHeap sep rfl free localPost
  have names := shift.naming
  have final := JournalAdapter.project a (done.resume.point.trans names.2.1)
    (done.resume.tag.trans names.1) (done.resume.exponent.trans names.2.2) idx ids rs
  have edit := done.edit
  have cache := done.cache
  rw [final] at edit cache
  let B' := snapshot (atExtra post e) g next fb
  have enlarged := edit.attach (retain next rest)
  have index := enlarged.archive.index
  have reg := shift.publishWith (B:=B') (kept regs) update
    (fun old live away => harvest old cut live away localHeap small rfl free _ _)
    index.joint index.aligned index.valid index.distinct
  exact ⟨k,B',split_,remote,reg,restore reg.forget done.root rfl enlarged.archive enlarged.stable,
    ⟨next,_,fb,rfl,retain next rest,⟨z,tab,edit,cache,arity⟩⟩,update⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
