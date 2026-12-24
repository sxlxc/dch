module

public import DCH.Unified.Bootstrap.Functor.TreeTransport
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)


variable {c : Registry.Native.Directory} {e : Registry.Native.Extra}
  {addr lo hi l h tk tk' : ℕ → ℕ} {pg : ℕ → PageSlot}
  {pt pt' : ℕ → Point} {tag tag' : Point → ℕ}
  {ts ts' rest : Rows 12} {res lines : Finset ℕ} {slot : ℕ → Slot S}
  {root nodes head : Word} {order arena : List ℕ} {m : RecordKeys.Mutable V}
  (hn : NavRep S c e addr lo hi l h tk pg pt tag ts (ts ∪ rest) res lines slot
    root nodes head order arena m)

theorem disjoint_tail {T R : Rows 12} {A : Finset ℕ}
    (sub : A ⊆ (T ∪ R).keys) (apart : Disjoint T.keys A) : A ⊆ R.keys := by
  rw [Finmap.keys_union] at sub
  exact fun i hi => (Finset.mem_union.mp (sub hi)).resolve_left
    (fun hT => Finset.disjoint_left.mp apart hT hi)

theorem reg_struct {k ref} (mem : ref ∈ c.nodes.live) :
    Registry.Native.loc c k ref ∈ navStructKeys c addr lo hi l h pg order lines := by
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨ref, mem, ?_⟩
  cases k with
  | none => simp [Registry.Native.loc]
  | some lane => cases lane <;> simp [Registry.Native.loc]

include hn

theorem nav_parts (d : ts.Disjoint rest) :
    rest.keys = navStructKeys c addr lo hi l h pg (rootNodes m.tree.root) lines ∪
      fleetKeys res slot := by
    have parts := hn.ownedPartition
    apply Finset.Subset.antisymm
    · intro i hi
      by_cases fl : i ∈ fleetKeys res slot
      · exact Finset.mem_union_right _ fl
      have hit : i ∈ (ts ∪ rest).keys \ fleetKeys res slot :=
        Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_right _ hi, fl⟩
      rw [parts] at hit
      exact Finset.mem_union_left _ ((Finset.mem_union.mp hit).resolve_left
        (fun mem => d i (Finmap.mem_keys.mp mem) (Finmap.mem_keys.mp hi)))
    · refine Finset.union_subset (disjoint_tail ?_ hn.ticketsDisjStruct)
        (disjoint_tail hn.bkt.fleet.keys_sub hn.ticketsDisjFleet)
      exact (Finset.subset_union_right.trans parts.symm.subset).trans Finset.sdiff_subset

theorem nav_buckets (d : ts.Disjoint rest) (d' : ts'.Disjoint rest)
    (inc : ts.keys ⊆ ts'.keys) (cl : Closed6 ts'.keys ts')
    (eq : ∀ i ∈ rest.keys, (ts' ∪ rest).lookup i = (ts ∪ rest).lookup i)
    (points : ∀ i ∈ lines, pt' i = pt i) :
    BucketRep S c e addr pt' (ts' ∪ rest) res slot m.db := by
  have parts := nav_parts hn d
  have hc : ∀ i ∈ navStructKeys c addr lo hi l h pg (rootNodes m.tree.root) lines,
      i ∈ rest.keys := fun _ hi => parts.symm ▸ Finset.mem_union_left _ hi
  have live : ∀ i, Incidence.Ref.line i ∈ c.nodes.live → pt' i = pt i :=
    fun i h => points i ((hn.liveLines i).mp h)
  have b : BucketRep S c e addr pt (ts' ∪ rest) res slot m.db := by
    apply PolyNavAlloc.BucketRep.replace_nonFleet hn.bkt
    · exact fun k ref mem => eq _ (hc _ (reg_struct mem))
    · exact fun i mem => eq i (by rw [parts]; exact Finset.mem_union_right _ mem)
    · intro r hr row rd
      rw [hn.resEq] at hr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
      have hit := hc (addr u) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u, hu, by simp [nodeOwnKeys]⟩)))
      exact ⟨row, (eq _ hit).trans rd, rfl, rfl⟩
    · intro i row rd nfl f a ptr
      by_cases belongs : i ∈ ts'
      · rw [Finmap.lookup_union_left belongs] at rd
        have hit := cl _ _ rd f a ptr
        refine Or.inl (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · rw [Finmap.keys_union]; exact Finset.mem_union_left _ hit
        · exact fun fl => d' a (Finmap.mem_keys.mp hit)
            (Finmap.mem_keys.mp (by rw [parts]; exact Finset.mem_union_right _ fl))
      · have rd' := rd
        rw [Finmap.lookup_union_right belongs] at rd'
        rw [eq _ (Finmap.mem_of_lookup_eq_some rd')] at rd
        refine (hn.bkt.closedNonFleet6 _ _ rd nfl f a ptr).imp_left ?_
        intro h
        obtain ⟨mem, outside⟩ := Finset.mem_sdiff.mp h
        rw [Finmap.keys_union] at mem
        rw [Finmap.keys_union]
        exact Finset.mem_sdiff.mpr ⟨Finset.union_subset_union inc (Finset.Subset.refl _) mem, outside⟩
  refine ⟨b.reg, b.regClosed, b.regIn, b.fleet, b.pages, b.pageInj, ?_, ?_,
    b.disjRegFleet, b.disjRegRes, b.closedNonFleet6⟩
  · intro i hi; rw [live i hi]; exact b.lines i hi
  · intro i j hi hj; rw [live i hi, live j hj]; exact b.pointInj i j hi hj

end DCH.Unified.Bootstrap.Functor
