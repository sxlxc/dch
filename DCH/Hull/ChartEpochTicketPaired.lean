module

public import DCH.Hull.ChartEpochTicketSingleton
public import DCH.Hull.ChartGroupWriterBorn
import Mathlib.Tactic

/-! A short chain needs only the two exterior keys. Successful endpoint searches preserve the paired root. -/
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

theorem PairedRoot.short (paired : PairedRoot idx) (c : Config)
    (ps : List Point) (h : ℕ) (pos : 0<h) (small : ps.length<2*h) :
    Buckets.Renew.Available c idx (Writer.reports h ps) := by
  obtain ⟨flat,sizes⟩ := packList_spec h pos ps
  unfold Writer.reports
  generalize eq : packList h ps=chunks at *
  cases chunks with
  | nil => exact .inl rfl
  | cons q tail =>
    cases tail with
    | cons r rest =>
      have left := (sizes q (.head _)).2.2.resolve_right (by simp)
      have right := (sizes r (by simp)).2.2.resolve_right (by simp)
      rw [←flat,List.flatten_cons,List.flatten_cons,List.length_append,List.length_append] at small
      omega
    | nil =>
      cases q with
      | nil => exact .inl rfl
      | cons x xs =>
        obtain ⟨k,t,root,cache,match_⟩ := (paired.found c x).resolve_left (by simp)
        exact .inr ⟨k,t,root,cache,match_⟩

theorem resident_pair (paired : PairedRoot idx)
    (ok : Buckets.Renew.Available c idx rs) :
    PairedRoot (Buckets.Stream.inserted c idx rs) := by
  induction rs generalizing idx with
  | nil => exact paired
  | cons r rs ih =>
    obtain ⟨k,t,root,cache,match_⟩ := ok.resolve_left (by simp)
    rw [(next_eq root cache match_).1]
    obtain ⟨x,rd,hit⟩ := paired
    exact ih ⟨x,rd,hit⟩ (.inr ⟨k,t,root,cache,match_.cons.2.2⟩)


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
