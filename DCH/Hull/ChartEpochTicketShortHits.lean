module

public import DCH.Hull.ChartEpochTicketShort
import Mathlib.Tactic

/-! Follow both sentinel comparisons at every intermediate state of a carry. Short queues leave the same endpoint pair available for the next operation. -/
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

open Epoch.Group
open Parametric.Outer
open Kinetic.Tournament

theorem PairedRoot.step (paired : PairedRoot idx) (a : State hs baseHeap j)
    (ids : List ℕ) (rs : List Sentinels.Symbolic.Report)
    (hit : Buckets.Renew.Available (bookConfig a.book j) idx rs) :
    PairedRoot (one a idx (.publish ids rs)).ret.data := by
  let d := bookConfig a.book j
  obtain ⟨x,r,cache⟩ := resident_pair paired hit
  have tree : (one a idx (.publish ids rs)).ret.data.tree=(Buckets.Stream.inserted d idx rs).tree := by
    rw [←JournalAdapter.project (c:=d) a rfl rfl rfl,←Buckets.Stream.actual_eq,Buckets.Payload.tree]
  exact ⟨x,by rw [tree];exact r,by rw [tree];exact cache⟩

theorem ShortQueue.hits (a : State hs baseHeap j) (short : ShortQueue j cs)
    (paired : PairedRoot idx) :
    Covered a idx cs ∧ PairedRoot (batch a idx cs).ret.data := by
  induction cs generalizing idx with
  | nil =>
    refine ⟨?_,paired⟩
    intro pre tail ids rs cut
    cases pre <;> contradiction
  | cons cmd cs ih =>
    obtain ⟨ids,ps,rfl,small⟩ := short cmd List.mem_cons_self
    have hit (d : Config) := paired.short d ps (rankBudget j) (Nat.add_pos_left (by decide) _) small
    have next := paired.step a ids _ (hit _)
    obtain ⟨rest,last⟩ := ih (fun x hx => short x (.tail _ hx)) next
    refine ⟨?_,last⟩
    intro pre tail ids' rs cut c tag
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := Sentinels.Symbolic.Call.publish.inj (List.cons.inj cut).1
      exact hit c
    | cons cmd pre =>
      obtain ⟨rfl,eq⟩ := List.cons.inj cut
      exact rest pre tail ids' rs eq c tag

theorem short_add (a : State hs baseHeap j) (p : Point) (big : 256≤j) (room fresh)
    (few : a.data.live.card+1<2*rankBudget j) (paired : PairedRoot a.data.idx) :
    let b := (a.add p big room fresh).ret
    Covered b a.data.idx (emitAdd a p big room fresh).journal.ret ∧ PairedRoot b.data.idx := by
  have short := ShortQueue.add a p big room fresh few
  obtain ⟨hits,after⟩ := short.hits (a.add p big room fresh).ret paired
  refine ⟨hits,?_⟩
  rw [(add_exact a p big room fresh).index]
  exact after

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
