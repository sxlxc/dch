module

public import DCH.Hull.ChartEpochTicketPlant
import Mathlib.Tactic

/-! Separate the active chart and the protected report packet from the primary memory. This proof partitions the heap without an extra scan. -/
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

/-- The local archive contains the command arguments, while the remaining
primary, owner and ticket rows stay in the caller's disjoint frame. -/
structure Isolated (a : State hs baseHeap j) (idx : Buckets.Epoch) (cs : List SCall)
    (s : Work 105) (h : Rows 6) (c : Config) (f : Fleet) (B : ArchiveRows)
    (fb : FallbackRow) (keep : BlockImage j → Prop := fun _ => True) : Prop where
  registry : Registered bank a idx cs ⟨s.extra,h⟩ c f B keep
  cut : B.fallback=some fb
  data : ∃own rest,h=own ∪ rest ∧ own.Disjoint rest ∧
    Archive c own f idx (frozen c f own) fb ∧ (frozen c f own).keys ⊆ B.rows.keys ∧
    Buckets.Stream.Stable c own f idx fb (s.extra (operand 105 2)) ∧
    ReadyQueue c (frozen c f own) fb (s.extra machine.cursor) cs

theorem overlay {x y : Rows 6} (left : Preserves x h) (right : Preserves y h) :
    Preserves (x ∪ y) h := by
  intro i v rd
  by_cases hit : i∈x
  · rw [Finmap.lookup_union_left hit] at rd
    exact left _ _ rd
  rw [Finmap.lookup_union_right hit] at rd
  exact right _ _ rd

variable {keep : BlockImage j → Prop}

theorem isolateRows {D : ArchiveRows} {row : FallbackRow}
    (reg : Registered bank a idx cs ⟨s.extra,h⟩ c f B keep) (cut : B.fallback=some row)
    (queue : ReadyQueue c B.rows row (s.extra (bank.saved 19)) cs)
    (archive : LocalIndex c h f idx (s.extra (operand 105 2)) D) (same : D.fallback=some row)
    (sub : D.rows.keys ⊆ B.rows.keys) :
    Isolated a idx cs s h c f B row keep := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,protected_,_⟩ := reg.queue
  obtain ⟨base,q,fb,arc,stable,read,small,eq_⟩ := archive.data
  have agree := Option.some.inj (eq_.symm.trans same)
  subst fb
  let own := B.rows ∪ base
  have saved : Preserves own h := overlay protected_.read read
  have include_ : Preserves base own := by
    intro i v rd
    obtain ⟨r,found⟩ := Finmap.mem_iff.mp (show i∈own from Finmap.mem_union.mpr
      (.inr (Finmap.mem_of_lookup_eq_some rd)))
    rw [found]
    exact (saved _ _ found).symm.trans (read _ _ rd)
  have full := Buckets.LeafPage.lift_archive arc include_
  obtain ⟨more,_⟩ := widen full
  obtain ⟨rest,eq,sep⟩ := extract saved
  have away : Preserves B.rows (frozen c f own) := by
    intro i v rd
    have free := (protected_.fixed i (Finmap.mem_of_lookup_eq_some rd)).1
    rw [frozen,mask_lookup,ite_eq_right free]
    exact retain _ _ _ _ rd
  refine ⟨reg,cut,own,rest,eq.trans (Finmap.union_comm_of_disjoint sep),
    fun i hi hj => sep i hj hi,more,?_,Buckets.Split.Log.extended stable include_,queue.more away⟩
  intro i hi
  rw [frozen,mask_keys,show own=B.rows ∪ base from rfl,Finmap.keys_union] at hi
  obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp hi
  exact (Finset.mem_union.mp mem).elim id fun hb => sub (small (Finset.mem_sdiff.mpr ⟨hb,off⟩))

theorem isolate (old : Buffered bank a idx cs ⟨s.extra,h⟩ c f A keep)
    (archive : LocalIndex c h f idx (s.extra (operand 105 2)) A) :
    ∃B fb,Isolated a idx cs s h c f B fb keep := by
  obtain ⟨B,row,prior,cut,agree,reg,queue⟩ := old.data
  obtain ⟨_,_,fb,_,_,_,_,name⟩ := archive.data
  exact ⟨B,row,isolateRows reg cut queue archive (by rw [agree fb name,name]) prior⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
