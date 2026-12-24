module

public import DCH.Hull.ChartEpochTicketCredit
public import DCH.Hull.ChartEpochTicketAddLeaf
import Mathlib.Tactic

/-! Identify the exact time allowance and number of edited lines of the physical loop with the state-based charges. -/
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

theorem same_allowance (M : ℕ) (pt : c.point=d.point) (tag : c.tag=d.tag)
    (exp : c.exponent=d.exponent) (idx : Buckets.Epoch) (ids : List ℕ)
    (rs : List Sentinels.Symbolic.Report) :
    allowance M c idx ids c.tag rs=allowance M d idx ids d.tag rs := by
  have eq (ep : Buckets.Epoch) (xs : Buckets.Batch.Edits) :
      Buckets.Batch.failures c ep xs=Buckets.Batch.failures d ep xs := by
    obtain ⟨_,left,right⟩ := ((Buckets.Batch.failures_real c ep xs).and
      (Buckets.Batch.failures_real d ep xs)).exists
    rw [pt,tag] at left
    exact left.trans right.symm
  unfold allowance
  dsimp only
  rw [eq]
  cases c
  cases d
  dsimp only at pt tag exp
  subst_vars
  rfl

theorem Resident.posted (ready : Resident a c idx cs fee n)
    (pt : c.point=a.book.decode) (tag : c.tag=a.book.tag) (exp : c.exponent=j) :
    fee=supplement navTime a idx cs ∧ n=(cs.map visits).sum := by
  induction ready with
  | nil => exact ⟨rfl,rfl⟩
  | @cons ids rs idx cs fee n history found tail ih =>
    refine ⟨?_,congrArg (_+·) ih.2⟩
    rw [ih.1,supplement,supplement,invoice,item]
    have h := same_allowance (d:=bookConfig a.book j) navTime pt tag exp idx ids rs
    rw [tag] at h
    rw [h]
    rfl

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
