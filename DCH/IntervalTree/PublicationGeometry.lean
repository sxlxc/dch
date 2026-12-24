module

public import DCH.IntervalTree.Published
import Mathlib.Tactic

/-! A complete published catalog supplies the geometric query invariant
at every stage of the dynamic transformation. No assumption on how
recently the chunk partition was built is needed. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Sentinels Kinetic
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

theorem Published.congr {s : Mutable H} {A tag rs ws} (pub : Published s A tag rs)
    (same : ∀ r, r ∈ rs ↔ r ∈ ws) : Published s A tag ws := by
  intro i q; rw [pub]; simp only [mentions,same]

theorem handles_append (tag : Point→ℕ) (a b : List Payload) :
    reportHandles tag (a++b)=reportHandles tag a++reportHandles tag b := List.flatMap_append ..

theorem reports_consistent {tag : Point→ℕ} {rs : List Payload} (simple : (reportHandles tag rs).Nodup) :
    ∀ i a b, mentions tag rs i a → mentions tag rs i b → a=b := by
  let pairs := rs.flatMap fun r => r.arcs.map (fun a => (tag a.point,r.row a))
  have eq : pairs.map Prod.fst=reportHandles tag rs := by simp [pairs,reportHandles,List.map_flatMap,Function.comp_def]
  have key := List.inj_on_of_nodup_map (eq ▸ simple)
  have member (i q) (w : mentions tag rs i q) : (i,q) ∈ pairs := by
    obtain ⟨r,hr,a,ha,rfl,rfl⟩ := w
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem ha⟩
  intro i a b h k
  exact congrArg Prod.snd (key (member i a h) (member i b k) rfl)

theorem block_handles {B h} (p : Maintained.Partition B h) (tag : Point→ℕ) :
    reportHandles tag (describe none none p.chunks).ret=(UpperChain B).map tag := by
  have ⟨chunks,good,_⟩ := describe_ok [] [] p.chunks B (by simpa using p.sequence.symm)
    (fun c hc => List.ne_nil_of_length_pos (p.packed c hc).1)
  let rs := (describe none none p.chunks).ret
  have arcs : rs.flatMap (fun r => r.arcs.map Arc.point)=rs.flatMap (fun r => r.chunk.lines) :=
    List.flatMap_congr (fun r hr => (good r hr).lines)
  have all := congrArg List.flatten chunks
  change rs.flatMap (fun r => r.chunk.lines)=p.chunks.flatten at all
  rw [←p.sequence,←all,←arcs,List.map_flatMap]
  simp [reportHandles,rs,Function.comp_def]

theorem catalog_handles {bs : Finset (Finset Point)} {h} (part : ∀ B, Maintained.Partition B h)
    (disjoint : (↑bs : Set (Finset Point)).Pairwise Disjoint) (point : ℕ→Point) (tag : Point→ℕ)
    (tickets : ∀ p ∈ bs.biUnion id, point (tag p)=p) : (reportHandles tag (catalogs (catalogsOf bs part))).Nodup := by
  have flatten : reportHandles tag (catalogs (catalogsOf bs part))=(bs.toList.flatMap UpperChain).map tag := by
    simp only [reportHandles,catalogs,catalogsOf,List.flatMap_map,List.flatMap_assoc,List.map_flatMap]
    apply List.flatMap_congr; intro B _
    exact block_handles (part B) tag
  rw [flatten]
  have contained (p) (hp : p ∈ bs.toList.flatMap UpperChain) : p ∈ bs.biUnion id := by
    obtain ⟨B,m,h⟩ := List.mem_flatMap.mp hp; exact Finset.mem_biUnion.mpr ⟨B,Finset.mem_toList.mp m,upperVertices_subset _ (mem_upperChain.mp h)⟩
  apply List.Nodup.map_on (fun x hx y hy eq => (tickets _ (contained _ hx)).symm.trans ((congrArg point eq).trans (tickets _ (contained _ hy))))
  apply List.nodup_flatMap.mpr
  refine ⟨fun B _ => (upperChain_increasing B).imp (fun lt eq => lt.ne (congrArg Prod.fst eq)),?_⟩
  apply bs.nodup_toList.imp_of_mem
  intro B C old new_ ne q hB hC
  exact Finset.disjoint_left.mp (disjoint (Finset.mem_toList.mp old) (Finset.mem_toList.mp new_) ne)
    (upperVertices_subset _ (mem_upperChain.mp hB)) (upperVertices_subset _ (mem_upperChain.mp hC))

theorem published_rep {j A} (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (bs : Finset (Finset Point))
    (parts : ∀ B, Maintained.Partition B (chunkSize j)) (s : Mutable H) (sound : Sound hp point (degree j) A s)
    (live : s.Within ((bs.biUnion id).image tag)) (tickets : ∀ p ∈ bs.biUnion id, point (tag p)=p)
    (bounded : ∀ x ∈ s.endpoints.root.forget.keys, x ∈ Icc (-1) 1) (pub : Published s A tag (catalogs (catalogsOf bs parts))) :
    Rep j hp point bs A s.toState := by
  let S := bs.biUnion id
  let rs := catalogs (catalogsOf bs parts)
  have source := (catalogs_spec bs parts).1
  have origin (r) (hr : r ∈ rs) (a : Arc) (ha : a ∈ r.arcs) :
      ∃ B ∈ bs, r.Good B ∧ r.chunk.asChunk ∈ Maintained.pieces (parts B).chunks ∧ a.point ∈ r.chunk.asChunk.lines ∧ a.point ∈ S := by
    obtain ⟨B,hB,good,piece⟩ := source r hr
    have line : a.point ∈ r.chunk.asChunk.lines := List.mem_toFinset.mpr (good.lines ▸ List.mem_map_of_mem ha)
    have inB := (Maintained.member_iff (parts B) a.point).mp ⟨_,piece,line⟩
    exact ⟨B,hB,good,piece,line,Finset.mem_biUnion.mpr ⟨B,hB,upperVertices_subset _ (mem_upperChain.mp inB)⟩⟩
  have record (i u) (kept : s.db.links.canonical.owner i=some u) : mentions tag rs i (s.bounds i,A i) :=
    (pub i _).mp (by simp [readRecord,kept])
  have known (i) (kept : s.db.links.canonical.owner i≠none) : tag (point i)=i := by
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp kept
    obtain ⟨r,hr,a,ha,idx,_⟩ := record i u hu
    obtain ⟨B,hB,good,piece,line,belongs⟩ := origin r hr a ha
    rw [←idx,tickets _ belongs]
  refine ⟨sound.tree,bounded,sound.store,sound.homes,fun i k a b eq => (known i a).symm.trans ((congrArg tag eq).trans (known k b)),⟨parts,?_⟩,sound.dense,?_,sound.cover,?_⟩
  · intro i u hu
    obtain ⟨r,hr,a,ha,idx,eq⟩ := record i u hu
    obtain ⟨B,hB,_,piece,line,belongs⟩ := origin r hr _ ha
    exact ⟨B,hB,_,piece,by rwa [←idx,tickets _ belongs],(congrArg Prod.fst eq).symm⟩
  · intro i u hu
    obtain ⟨p,m,rfl⟩ := Finset.mem_image.mp (live i u hu); rwa [tickets _ m]
  · intro B hB p vertex
    obtain ⟨r,hr,a,ha,eq,good⟩ := (catalogs_spec bs parts).2 B hB p vertex
    have ticket := tickets p (Finset.mem_biUnion.mpr ⟨_,hB,upperVertices_subset _ (mem_upperChain.mp vertex)⟩)
    have row := (pub (tag p) (r.row a)).mpr ⟨r,hr,a,ha,congrArg tag eq,rfl⟩
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (show s.db.links.canonical.owner (tag p)≠none by intro e; simp [readRecord,e] at row)
    simp only [readRecord,hu,Option.map_some,Option.some.injEq] at row
    refine ⟨tag p,ticket,?_⟩
    rintro y ⟨x,hx,rfl⟩
    rw [show A (tag p)=(r.row a).2 from congrArg Prod.snd row]
    obtain ⟨lo,hi⟩ := ((good.arcs_ok _ ha).2.2.2 x).mp (eq ▸ hx)
    exact ⟨strict.monotone lo,strict.monotone hi⟩

end DCH.IntervalTree.Maintenance
