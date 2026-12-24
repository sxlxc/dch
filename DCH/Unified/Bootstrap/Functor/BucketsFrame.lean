module

public import DCH.Unified.Bootstrap.Functor.SplitList
public import DCH.Unified.Bootstrap.PolyNavAlloc
import all DCH.Unified.Bootstrap.PolyNavAlloc
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavAlloc
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageRepair
open DCH.Unified.Bootstrap.PolyNav
open DCH.Unified.Bootstrap.PolyNavSplit
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

theorem SafeBuckets.replace_nonFleet {S : PhysSecondary hp X}
    {c e page point owned owned' resSet slot db}
    (hb : SafeBuckets S c e page point owned resSet slot db)
    (hkeepReg : ∀ k ref, ref ∈ c.nodes.live →
      owned'.lookup (Registry.Native.loc c k ref) = owned.lookup (Registry.Native.loc c k ref))
    (hkeepFl : ∀ i ∈ fleetKeys resSet slot, owned'.lookup i = owned.lookup i)
    (hkeepRes : ∀ r ∈ resSet, ∀ rRow, owned.lookup r = some rRow →
      ∃ rRow', owned'.lookup r = some rRow' ∧ rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2)
    (hclosed' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ owned'.keys \ fleetKeys resSet slot ∨ (∃ s ∈ resSet, a = (slot s).header)) :
    SafeBuckets S c e page point owned' resSet slot db :=
  ⟨BucketRep.replace_nonFleet hb.toBucketRep hkeepReg hkeepFl hkeepRes hclosed',
    hb.blanks.copy hkeepReg⟩

theorem SafeBuckets.absorb_nonFleet {S : PhysSecondary hp X}
    {c e page point owned extra resSet slot db}
    (hb : SafeBuckets S c e page point owned resSet slot db)
    (hdis : extra.Disjoint owned)
    (hexClosed6 : ∀ j row, extra.lookup j = some row →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ (extra ∪ owned).keys \ fleetKeys resSet slot ∨ (∃ s ∈ resSet, a = (slot s).header)) :
    SafeBuckets S c e page point (extra ∪ owned) resSet slot db := by
  have hkeepOwn : ∀ j ∈ owned.keys, (extra ∪ owned).lookup j = owned.lookup j := fun j hj =>
    Finmap.lookup_union_right (fun hm => hdis j hm (Finmap.mem_keys.mp hj))
  refine SafeBuckets.replace_nonFleet hb
    (fun k ref href => hkeepOwn _ (hb.regIn k ref href))
    (fun i hi => hkeepOwn i (hb.fleet.keys_sub hi))
    (fun r hr rRow rd => ⟨rRow, (hkeepOwn r (Finmap.mem_of_lookup_eq_some rd)).trans rd, rfl, rfl⟩)
    (fun j row rd hjNF f a hf => ?_)
  by_cases hjE : j ∈ extra
  · rw [Finmap.lookup_union_left hjE] at rd
    exact hexClosed6 j row rd f a hf
  · rw [Finmap.lookup_union_right hjE] at rd
    rcases hb.closedNonFleet6 j row rd hjNF f a hf with h1 | h2
    · left
      rw [Finset.mem_sdiff] at h1 ⊢
      rw [Finmap.keys_union]
      exact ⟨Finset.mem_union_right _ h1.1, h1.2⟩
    · exact .inr h2

end DCH.Unified.Bootstrap.PolyNavAlloc
