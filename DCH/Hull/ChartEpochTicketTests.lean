module

public import DCH.Hull.ChartEpochTicketContext
import Mathlib.Tactic

/-! Count failed transfers directly from the physical schedule. The projection holds before using any bounds on the secondary history. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Buckets (Config)
open Buckets.Stream (inserted schedule removed)
open Maintenance Perturb Filter
open Sentinels.Symbolic (Report editReal retired powers)
namespace Terminal

variable {c : Config} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}
  {v : ℝ → Point → Point} {getId : ℝ → Point → ℕ}

local notation "base" => baseHeap.toVerticalHeap

open Buckets

def trials (c : Config) (idx : Buckets.Epoch) (ids : List ℕ) (rs : List Report) :=
  let live := removed c (inserted c idx rs) ids
  Batch.failures c live (schedule c live c.tag rs)

def Agrees (tag : Point→ℕ) (v : ℝ→Point→Point) (getId : ℝ→Point→ℕ) (rs : List Report) :=
  ∀ r ∈ rs, ∀ᶠ η in PositiveLimit,r.Ordered tag η ∧ r.Tickets (v η) (getId η) tag

theorem transfer_rows (c : Config) (idx : Buckets.Epoch) (ids : List ℕ)
    (agree : Agrees c.tag v getId rs) :
    ∀ᶠ η in PositiveLimit,(schedule c (removed c idx ids) c.tag rs).map (editReal c.tag η)=
      (rs.map (Report.real (v η) c.tag η)).flatMap (resolve (idx.real c.tag η) (getId η)) := by
  have all_ := (eventually_all_finset rs.toFinset).mpr
    (fun r m => agree r (List.mem_toFinset.mp m))
  filter_upwards [Buckets.Stream.located c idx rs,all_] with η found ok
  rw [Stream.removed,Buckets.Stream.schedule_after,schedule,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro r hr
  obtain ⟨ord,labels⟩ := ok r (List.mem_toFinset.mpr hr)
  obtain ⟨lo,hi⟩ := r.range_extents c.tag η (v η) ord
  have match_ := found r hr
  unfold Packet.Located at match_
  change (Packet.chunkEdits c idx c.tag r).map _=
    resolve (idx.real c.tag η) (getId η) (r.real (v η) c.tag η)
  rw [Packet.chunkEdits,resolve,lo,hi,Sentinels.Symbolic.Leaf.encode_raw,
    Sentinels.Symbolic.Leaf.encode_raw,match_]
  cases Locate.destination c idx r.lo r.hi with
  | none => rfl
  | some u => exact (Sentinels.Symbolic.blockEdits_real _ _ _ _ _ _ _ ord labels).symm

theorem trials_real (c : Config) (idx : Buckets.Epoch) (ids : List ℕ)
    (agree : Agrees c.tag v getId rs) :
    ∀ᶠ η in PositiveLimit,trials c idx ids rs=tested base c.point (getId η)
      (degree c.exponent) (idx.real c.tag η) ids (rs.map (Report.real (v η) c.tag η)) := by
  let mid := inserted c idx rs
  let clean := removed c mid ids
  have all_ := (eventually_all_finset rs.toFinset).mpr
    (fun r m => (agree r (List.mem_toFinset.mp m)).mono fun _ h => h.1)
  filter_upwards [all_,(Sentinels.Symbolic.keys_real base c.point c.tag (degree c.exponent)
    idx (Sentinels.Symbolic.endpoints rs)).2,
    (Sentinels.Symbolic.writeAll_real base c.point c.tag mid (retired ids)).2,
    transfer_rows c mid ids agree, Batch.failures_real c clean (schedule c clean c.tag rs)]
    with η ord initial retire rows failures
  have first : (Maintenance.keys base (degree c.exponent) c.point (idx.real c.tag η)
      ((Sentinels.Symbolic.endpoints rs).map (fun x => x.value c.tag η))).ret=mid.real c.tag η :=
    congrArg Cslib.Algorithms.Lean.TimeM.ret initial
  rw [Sentinels.Symbolic.retired_real] at retire
  have drop : (Maintenance.writeAll base c.point (mid.real c.tag η) (retiredRows ids)).ret=
      clean.real c.tag η := congrArg Cslib.Algorithms.Lean.TimeM.ret retire
  unfold trials tested
  dsimp only
  rw [Sentinels.Symbolic.endpoints_real _ _ _ _ (fun r m => ord r (List.mem_toFinset.mpr m)),
    first,drop]
  rw [rows] at failures
  exact failures

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
