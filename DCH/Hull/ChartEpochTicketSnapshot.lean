module

public import DCH.Hull.ChartEpochTicketIsolate
import Mathlib.Tactic

/-! Return the chart with a protected read footprint. The proof uses the same addresses as the publication trace. -/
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

def snapshot (d : Config) (g : Fleet) (next : Rows 6) (fb : FallbackRow) : ArchiveRows :=
  ⟨frozen d g next,some fb⟩

/-- The relative footprint after a publication excludes the old primary rows
and every address belonging to a live resident or registry entry. -/
theorem harvest {w book : Rows 6} {H : Rows 9} {mate : ℕ→ℕ} {td : TicketTree.Directory}
    {xs : List ℕ} {row : Option FallbackRow}
    (old : Protected B h c f w book H mate td xs row)
    (cut : B.fallback=some fb)
    (live : ∀i,i∈w ∨ i∈book ∨ i∈td.area ∨ i∈xs → i∈h.keys)
    (remote : Remote c f w book td xs)
    (before : h=own ∪ rest) (small : (frozen c f own).keys ⊆ B.rows.keys)
    (after : k=next ∪ rest) (apart : next.Disjoint rest) (d : Config) (g : Fleet) :
    Protected (snapshot d g next fb) k d g w book H mate td xs row := by
  refine ⟨?_,?_,?_⟩
  · intro x eq
    exact old.cut x (cut.trans eq)
  · intro i v rd
    rw [after]
    exact retain _ _ _ _ (Buckets.PairPage.mask_keep next (d.area g) _ _ rd)
  · intro i hi
    change i∈(frozen d g next).keys at hi
    rw [frozen,mask_keys] at hi
    obtain ⟨actual,off⟩ := Finset.mem_sdiff.mp hi
    have prior (hit : i∈w ∨ i∈book ∨ i∈td.area ∨ i∈xs) : i∈B.rows.keys := by
      have mem := live i hit
      rw [before,Finmap.keys_union] at mem
      apply small
      rw [frozen,mask_keys]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp mem).resolve_right
        (apart _ actual),remote _ hit⟩
    exact ⟨off,fun hit => (old.fixed i (prior (.inr (.inr (.inl hit))))).2.1 hit,
      fun hit => (old.fixed i (prior (.inr (.inr (.inr hit))))).2.2.1 hit,
      fun hit => (old.fixed i (prior (.inr (.inl hit)))).2.2.2.1 hit,
      fun hit => (old.fixed i (prior (.inl hit))).2.2.2.2 hit⟩

theorem joinResult (arc : Archive c own f idx q fb)
    (final : Buckets.At d next g out)
    (before : h=own ∪ rest) (sep : own.Disjoint rest)
    (after : k=next ∪ rest) (dis : next.Disjoint rest)
    (post_ : Publication c d f g own next) : Publication c d f g h k := by
  have keep (i) (hi : i∈h.keys) (away : i∉c.area f) :
      k.lookup i=h.lookup i ∧ i∉d.area g := by
    rw [before,Finmap.keys_union] at hi
    rcases Finset.mem_union.mp hi with mem|mem
    · have read := post_.rows i mem away
      obtain ⟨v,rd⟩ := Finmap.mem_iff.mp mem
      have hit := Finmap.mem_of_lookup_eq_some (read.trans rd)
      rw [before,after,Finmap.lookup_union_left mem,Finmap.lookup_union_left hit]
      exact ⟨read,post_.remote _ mem away⟩
    · have prev : i∉own := fun hx => sep _ hx mem
      have now : i∉next := fun hx => dis _ hx mem
      rw [before,after,Finmap.lookup_union_right prev,Finmap.lookup_union_right now]
      exact ⟨rfl,fun hx => now (final.joint.live hx)⟩
  refine ⟨post_.point,post_.tag,post_.exponent,post_.line,post_.labels,?_,
    fun i hi off => (keep i hi off).1,fun i hi off => (keep i hi off).2⟩
  intro i hi
  have nw := line_live final ((post_.line i).mpr hi)
  rw [post_.labels i hi] at nw
  rw [before,after,Finmap.lookup_union_left (line_live arc.index hi),Finmap.lookup_union_left nw]
  exact post_.descriptors i hi

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
