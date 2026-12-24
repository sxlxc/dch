module

public import DCH.Unified.Bootstrap.Functor.NavPartition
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

include hn in
theorem move_nav (d : ts.Disjoint rest) (d' : ts'.Disjoint rest)
    (inc : ts.keys ⊆ ts'.keys) (cl : Closed6 ts'.keys ts') (pts : PointsKept ts ts')
    (points : ∀ i ∈ lines, pt' i = pt i)
    (names : ∀ i ∈ lines, RecordKeys.Row.ofPoint tag' (pt' i) = RecordKeys.Row.ofPoint tag (pt i))
    (stable : ∀ i ∈ lines, tk' i = tk i)
    (six : ∀ i ∈ lines, ∀ w, ts.lookup (tk i) = some w →
      ∃ w', ts'.lookup (tk i) = some w' ∧ w' 6 = w 6) :
    NavRep S c e addr lo hi l h tk' pg pt' tag' ts' (ts' ∪ rest) res lines slot
      root nodes head order arena m := by
  have parts := nav_parts hn d
  have eq : ∀ i ∈ rest.keys, (ts' ∪ rest).lookup i = (ts ∪ rest).lookup i := by
    intro i mem
    have z := Finmap.mem_keys.mp mem
    rw [Finmap.lookup_union_right (fun ht => d' i ht z), Finmap.lookup_union_right (fun ht => d i ht z)]
  let A := navStructKeys c addr lo hi l h pg (rootNodes m.tree.root) lines
  have same : ∀ i ∈ A, (ts' ∪ rest).lookup i = (ts ∪ rest).lookup i :=
    fun i hi => eq i (by rw [parts]; exact Finset.mem_union_left _ hi)
  have node : ∀ u ∈ rootNodes m.tree.root, ∀ i ∈ nodeOwnKeys addr lo hi pg u,
      (ts' ∪ rest).lookup i = (ts ∪ rest).lookup i := fun u hu i hi =>
    same i (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨u, List.mem_toFinset.mpr hu, hi⟩)))
  have reg : ∀ i ∈ lines, (ts' ∪ rest).lookup (c.nodes.address (.line i)) =
      (ts ∪ rest).lookup (c.nodes.address (.line i)) :=
    fun i hi => same _ (reg_struct (k := none) ((hn.liveLines i).mpr hi))
  have dis : Disjoint ts'.keys (A ∪ fleetKeys res slot) :=
    Finset.disjoint_left.mpr fun i hit mem => d' i (Finmap.mem_keys.mp hit)
      (Finmap.mem_keys.mp (parts.symm ▸ mem))
  obtain ⟨ds, df⟩ := Finset.disjoint_union_right.mp dis
  refine ⟨nav_buckets hn d d' inc cl eq points, move_root hn.tree pts node,
    hn.nodesNd, hn.nodesFresh, hn.resEq, hn.liveHeads, hn.liveLines, ?_, df, ds, hn.structDisjFleet,
    ?_, hn.nodeOwnDisj, hn.nodePageDisjHdr, hn.nodeDisjBnd, hn.bndDisj, hn.bndDistinct,
    hn.nodeDisjReg, hn.bndDisjReg, ?_, hn.nodeOrderPerm, spineAt_mono hn.nodeSpine ?_,
    hn.nodeArHead, hn.lineOrderPerm, spineAt_mono hn.lineSpine ?_, hn.lineArHead, hn.freshEmpty⟩
  · exact fun i row rd => (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd
  · rw [Finmap.keys_union, parts, ← Finset.union_assoc,
      Finset.union_sdiff_cancel_right (Finset.disjoint_union_left.mpr ⟨df, hn.structDisjFleet⟩)]
  · intro i mem
    have bnd : ∀ z ∈ ({l i, h i} : Finset ℕ), (ts' ∪ rest).lookup z = (ts ∪ rest).lookup z :=
      fun z hz => same z (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, mem, hz⟩)))
    obtain ⟨⟨row, rd, fields⟩, lk, hk, pt, w, read, link⟩ := hn.lineBounds i mem
    rw [stable i mem, names i mem]
    refine ⟨⟨row, (reg _ mem).trans rd, fields⟩, move_key (lk.mono (bnd _ (by simp))) pts,
      move_key (hk.mono (bnd _ (by simp))) pts, pts _ _ pt, ?_⟩
    obtain ⟨v, old, _⟩ := pt
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some old)] at read
    obtain ⟨w', read', keep⟩ := six i mem w read
    exact ⟨w', (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read')).trans read', keep.trans link⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have mem := List.mem_toFinset.mpr hi
    rw [hn.nodeOrderPerm.2] at mem
    exact node i (List.mem_toFinset.mp mem) _ (by simp [nodeOwnKeys])
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact reg i (hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi)

end DCH.Unified.Bootstrap.Functor
