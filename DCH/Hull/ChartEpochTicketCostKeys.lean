module

public import DCH.Hull.ChartEpochTicketCostScope
import Mathlib.Tactic

/-! The actual endpoints, retirements, report destinations and line writes on a publication are unchanged by future ticket issues. -/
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

open Sentinels.Symbolic.Support
open Buckets
variable {d : Config} {S : Set Point} {L : Set ℕ}


theorem Extension.keys (agree : Extension S L c d) (ok : mutable S L idx)
    (good : all (report S) rs) :
    inserted c idx rs=inserted d idx rs ∧ mutable S L (inserted c idx rs) := by
  have h := walk_eq (fun z vz x hx => insertion base agree.ex agree.decoder
    (degree c.exponent) z vz x hx) idx ok (Sentinels.Symbolic.endpoints rs) (fun x m => by
      obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp m
      rcases List.mem_cons.mp m with rfl|m
      · exact (good _ hr).1
      · obtain rfl := List.mem_singleton.mp m;exact (good _ hr).2.1)
  refine ⟨?_,h.2⟩
  unfold inserted Sentinels.Symbolic.keys
  rw [←agree.height,h.1]

theorem Extension.chunk (agree : Extension S L c d) (ok : mutable S L idx)
    (r : Report) (good : report S r) :
    Packet.chunkEdits c idx c.tag r=Packet.chunkEdits d idx d.tag r ∧
      scopedEdits S L (Packet.chunkEdits c idx c.tag r) := by
  have home := location_eq agree.ex idx ok.1 r.lo r.hi good.1 good.2.1
  unfold Packet.chunkEdits Locate.destination Locate.location
  rw [←home]
  cases (Sentinels.Symbolic.location (powers c.tag) idx r.lo r.hi).ret.data with
  | none => exact ⟨rfl,by simp [Packet.edits,scopedEdits]⟩
  | some u =>
    constructor
    · apply List.map_congr_left
      intro a mem
      rw [(agree.tags a.point (good.2.2 a mem).1).1]
    · intro e m
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
      obtain ⟨hit,l,h⟩ := good.2.2 a ha
      exact ⟨(agree.tags a.point hit).2,fun t mem => Option.some.inj mem ▸ ⟨good.1,good.2.1,l,h⟩⟩

theorem Extension.trials_eq (agree : Extension S L c d) (ok : mutable S L idx)
    (inside : all (·∈L) ids) (good : all (report S) rs) : trials c idx ids rs=trials d idx ids rs := by
  obtain ⟨first,mid⟩ := agree.keys ok good
  obtain ⟨_,same,live⟩ := agree.rows mid (retired ids) (by
    intro x m
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp m
    exact ⟨inside i mem,by simp⟩)
  let m := Stream.removed c (inserted c idx rs) ids
  have clean : m=Stream.removed d (inserted d idx rs) ids := by
    rw [←first];exact same
  have next : schedule c m c.tag rs=schedule d m d.tag rs :=
    List.flatMap_congr fun r hr => (agree.chunk live r (good _ hr)).1
  have valid : scopedEdits S L (schedule c m c.tag rs) := by
    intro e mem
    obtain ⟨r,hr,hit⟩ := List.mem_flatMap.mp mem
    exact (agree.chunk live r (good _ hr)).2 _ hit
  change Batch.failures c m (schedule c m c.tag rs)=_
  unfold trials
  dsimp only
  rw [←clean,←next]
  exact (agree.rows live _ valid).1

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
