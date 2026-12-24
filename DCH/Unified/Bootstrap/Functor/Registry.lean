module

public import DCH.Unified.Bootstrap.PolyFleet
import all DCH.Unified.Bootstrap.PolyFleet
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyFleet
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Merger.Physical.BridgeCode (Script Atom ops assign)
open CostShadow
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


/-- A line header uses fields 6 and 7 for its two permanent bound keys.
All other upper data fields in the registry stay blank. -/
def RegistryBlanks (c : Registry.Native.Directory) (owned : Rows 12) : Prop :=
  ∀ k ref, ref ∈ c.nodes.live → ∀ row, owned.lookup (Registry.Native.loc c k ref) = some row →
    ∀ i : Fin 4, (k = none → (∃ n, ref = .line n) → 2 ≤ i.val) → row (Fin.natAdd 6 (Fin.castAdd 2 i)) = .nil

structure SafeBuckets (S : PhysSecondary hp X)
    (c : Registry.Native.Directory) (e : Registry.Native.Extra)
    (page : ℕ → ℕ) (point : ℕ → Point) (owned : Rows 12)
    (resSet : Finset ℕ) (m : ℕ → Slot S) (db : BucketMemory.State V) : Prop
    extends BucketRep S c e page point owned resSet m db where
  blanks : RegistryBlanks c owned

theorem RegistryBlanks.copy {c o p} (h : RegistryBlanks c o)
    (same : ∀ k ref, ref ∈ c.nodes.live →
      Finmap.lookup (Registry.Native.loc c k ref) p = o.lookup (Registry.Native.loc c k ref)) :
    RegistryBlanks c p := by
  intro k ref live r rd
  exact h k ref live r ((same k ref live).symm.trans rd)

theorem SafeBuckets.after_regEdit {S : PhysSecondary hp X} {c e page point owned owned' resSet m db}
    (hrep : SafeBuckets S c e page point owned resSet m db)
    {w : Registry.Field} {i : ℕ} {dest : Option ℕ}
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (hroom : Registry.Native.Room c dest)
    (hreg' : Registry.Native.At c e (Barrier.projectN 6 owned') (Registry.edit w db.links i dest).ret)
    (hkeys' : owned'.keys = owned.keys)
    (hkeep : ∀ j, j ∉ c.areaAll → owned'.lookup j = owned.lookup j)
    (high : ∀ j row, owned.lookup j = some row →
      ∃ row', owned'.lookup j = some row' ∧
        ∀ f : Fin 6, row' (Fin.natAdd 6 f) = row (Fin.natAdd 6 f)) :
    SafeBuckets S c e page point owned' resSet m { db with links := (Registry.edit w db.links i dest).ret } ∧
    nonFleet owned' resSet m = nonFleet owned resSet m ∧
    NonFleetKept c resSet m m owned owned' := by
  obtain ⟨post, size, kept⟩ := hrep.toBucketRep.after_regEdit hline hroom hreg' hkeys' hkeep
  refine ⟨⟨post, ?_⟩, size, kept⟩
  intro k ref live row rd i allow
  obtain ⟨old, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (hrep.regIn k ref live))
  obtain ⟨w, hit, fields⟩ := high _ old read
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  exact (fields (Fin.castAdd 2 i)).trans (hrep.blanks k ref live old read i allow)

theorem SafeBuckets.after_slot {S : PhysSecondary hp X} {c e page point owned resSet m db}
    (hrep : SafeBuckets S c e page point owned resSet m db)
    {u : ℕ} (hu : Incidence.Ref.head u ∈ c.nodes.live)
    {ownedS' : Rows 12} {st' : S.State} {hNew : SecondaryStore.State V}
    (hdis : ownedS'.Disjoint (dropKeys owned (m (page u)).owned.keys))
    (hat : S.At (ownedS' ∪ dropKeys owned (m (page u)).owned.keys) (page u) (m (page u)).header st' ownedS')
    (hpres : ∀ oldA newA, (m (page u)).owned.lookup (m (page u)).header = some oldA →
      ownedS'.lookup (m (page u)).header = some newA →
      newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11)
    (hmod : S.model st' = hNew.heap)
    (hpts : S.points st' = Columns.Dictionary.contents hNew.members)
    (hhist : S.history st' = hNew.epoch.history) :
    let r := page u
    let owned' := ownedS' ∪ dropKeys owned (m r).owned.keys
    let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
    let db' : BucketMemory.State V := ⟨db.links, Function.update db.heaps u hNew⟩
    SafeBuckets S c e page point owned' resSet m' db' ∧
    fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' ∧
    nonFleet owned' resSet m' = nonFleet owned resSet m ∧
    NonFleetKept c resSet m m' owned owned' := by
  obtain ⟨post, credit, size, kept⟩ := hrep.toBucketRep.after_slot hu hdis hat hpres hmod hpts hhist
  refine ⟨⟨post, hrep.blanks.copy ?_⟩, credit, size, kept⟩
  intro k ref live
  have ne : Registry.Native.loc c k ref ∉ (m (page u)).owned.keys :=
    fun h => hrep.disjRegFleet k ref live (Finset.mem_biUnion.mpr ⟨page u, (hrep.pages u hu).1, h⟩)
  have mem : Registry.Native.loc c k ref ∈ dropKeys owned (m (page u)).owned.keys :=
    Finmap.mem_keys.mp (by rw [dropKeys_keys]; exact Finset.mem_sdiff.mpr ⟨hrep.regIn k ref live, ne⟩)
  rw [Finmap.lookup_union_right (fun h => hdis _ h mem), dropKeys_lookup, ite_eq_right ne]

end DCH.Unified.Bootstrap.PolyFleet
