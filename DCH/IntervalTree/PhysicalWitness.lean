module

public import DCH.IntervalTree.TransactionSpans
public import DCH.Parametric.Population
import Mathlib.Tactic

/-! Instantiate witness spans with the current mutable interval tree.
Failure of a real cached comparison in a deletion patch is charged
either to an old adjacent vertex or to the previously hidden line in
the ledger's resurfacing list. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Envelope Ledger Cslib.Algorithms.Lean Set Sentinels Finset
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

def held (S : Finset Point) (tag : Point→ℕ) (s : Mutable H) := S.filter (fun p => s.db.links.actual.owner (tag p)≠none)

def population (bs : Finset (Finset Point)) (tag : Point→ℕ) (s : Mutable H) (A : ℕ→Set ℝ) : Population :=
  ⟨bs,held (bs.biUnion id) tag s,fun p => pledge s A (tag p)⟩

theorem vertex_pledge {h s A tag bs part} (pub : Published (H:=H) s A tag (catalogs (catalogsOf (h:=h) bs part)))
    {B} (hB : B ∈ bs) {p} (vertex : p ∈ UpperChain B) : activity B p=pledge s A (tag p) := by
  obtain ⟨r,hr,a,ha,eq,good⟩ := (catalogs_spec bs part).2 B hB p vertex
  have read := (pub (tag p) (r.row a)).mpr ⟨r,hr,a,ha,congrArg tag eq,rfl⟩
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (show s.db.links.canonical.owner (tag p)≠none by intro e; simp [readRecord,e] at read)
  simp only [readRecord,hu,Option.map_some,Option.some.injEq] at read
  have arc : A (tag p)=(r.row a).2 := congrArg Prod.snd read
  rw [pledge,ite_eq_right (hu ▸ by simp),arc]
  ext x; change x ∈ activity B p ↔ encode a.lo≤finite x ∧ finite x≤encode a.hi
  rw [←eq,(good.arcs_ok a ha).2.2.2]
  exact and_congr strict.le_iff_le.symm strict.le_iff_le.symm

theorem population_join {h s A tag bs part} (pub : Published (H:=H) s A tag (catalogs (catalogsOf (h:=h) bs part)))
    (chosen : Finset (Finset Point)) (inside : chosen⊆bs) (rank : ℕ) :
    Outer.PopulationGeometry (population bs tag s A) (.join chosen rank) := by
  intro B hB p hp _
  exact (vertex_pledge pub (inside hB) (mem_upperChain.mpr (mem_vertexFinset.mp hp))).le

theorem hidden_off {h tag} {bs : Finset (Finset Point)} {part : ∀ B,Maintained.Partition B h} (point : ℕ→Point) (tickets : ∀ p ∈ bs.biUnion id, point (tag p)=p)
    (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint) {B : Finset Point} (hB : B ∈ bs) {p : Point}
    (inB : p ∈ B) (hidden : p ∉ vertexFinset B) :
    tag p ∉ reportHandles tag (catalogs (catalogsOf (h:=h) bs part)) := by
  intro appears; obtain ⟨_,r,hr,a,ha,sameTag,_⟩ := mem_reportHandles.mp appears
  obtain ⟨C,hC,v,piece⟩ := (catalogs_spec bs part).1 r hr
  have inC := (Maintained.member_iff (part C) a.point).mp ⟨_,piece,List.mem_toFinset.mpr (v.lines ▸ List.mem_map_of_mem ha)⟩
  have mem := upperVertices_subset _ (mem_upperChain.mp inC)
  have same : a.point=p := (tickets _ (mem_biUnion.mpr ⟨_,hC,mem⟩)).symm.trans ((congrArg point sameTag).trans (tickets _ (mem_biUnion.mpr ⟨_,hB,inB⟩)))
  have block : C=B := by by_contra ne; exact disjoint_left.mp (apart hC hB ne) (same ▸ mem) inB
  exact hidden (mem_vertexFinset.mpr (block ▸ same ▸ mem_upperChain.mp inC))

/-- Check the placement mutation after changing the block family. The
only lines that can acquire a new physical handle in the interval tree
belong to the published new envelopes. -/
theorem placement_guard {h} (point : ℕ→Point) (tag : Point→ℕ) (oldS : Finset Point) (bs : Finset (Finset Point))
    (part : ∀ B,Maintained.Partition B h) (s t : Mutable H) (A B : ℕ→Set ℝ)
    (prior : ∀ p ∈ bs.biUnion id, p ∈ oldS) (tickets : ∀ p ∈ bs.biUnion id,point (tag p)=p)
    (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint)
    (kept : ∀ p, tag p ∉ reportHandles tag (catalogs (catalogsOf bs part)) → Kept s t A B (tag p)) :
    let w : Population := ⟨bs,held oldS tag s,fun p => pledge s A (tag p)⟩
    Outer.PopulationGeometry w (.place (held (bs.biUnion id) tag t) (fun p => pledge t B (tag p))) := by
  dsimp only
  intro C member p hidden
  obtain ⟨old,off⟩ := mem_sdiff.mp hidden
  obtain ⟨belongs,retained⟩ := mem_inter.mp old
  obtain ⟨live,phys⟩ := mem_filter.mp retained
  obtain ⟨was,wide⟩ := kept p (hidden_off point tickets apart member belongs off) phys
  exact ⟨mem_filter.mpr ⟨prior p live,was⟩,wide⟩

/-- The forced comparison at an intermediate write implies a failure
against the pre-operation witness span. -/
theorem prefix_failure {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (gone : List ℕ) (rs : List Payload) (old : ∀ i ∈ gone,i ∈ pool) (new_ : ∀ r ∈ rs, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (geo : ∀ r ∈ rs, ∃ B,r.Good B) (i : ℕ) (pre : List Edit) (remaining : List Edit)
    (r : Payload) (S : Finset Point) (ok : r.Good S) (a : Arc) (ha : a ∈ r.arcs) (u : ℕ)
    (safe : ∀ e ∈ pre, i≠e.1 ∨ e.2=none) :
    let mid := (keys hp g point s (endpointStream rs)).ret
    let es := retiredRows gone++rs.flatMap (resolve mid tag)
    let current := (writeAll hp point mid pre).ret
    es=pre++remaining → BucketMemory.forced current.extents (current.db.links.actual.owner i) (some ⟨u,a.lo,a.hi⟩) →
      s.db.links.actual.owner i≠none ∧ ¬activity S a.point⊆pledge s A i := by
  let mid := (keys hp g point s (endpointStream rs)).ret
  let current := (writeAll hp point mid pre).ret
  dsimp only
  intro rows forced
  have ⟨mv,sc,_,_,_⟩ := keys_sound hg hp point s v pool scope (endpointStream rs)
  have ⟨reg,good,_⟩ := resolved_valid hg hp point tag s v pool scope gone rs old new_ geo
  rw [rows] at reg good
  have reg' e (m : e ∈ pre) := reg e (List.mem_append_left _ m)
  have good' e (m : e ∈ pre) := good e (List.mem_append_left _ m)
  have cv := (writeAll_sound hp point mid mv pool sc inj pre reg' good').1
  have a := (keys_pledge hg hp point s v pool scope _ i).trans (writes_pledge hp point mid mv pool sc inj pre reg' good' i safe)
  obtain ⟨held,miss⟩ := (forced_iff current i r ok _ ha u).mp forced
  exact ⟨(a held).1,fun inside => miss (inside.trans ((a held).2.trans (pledge_span hp point current cv i)))⟩

theorem erase_charge (S : Finset Point) (p a : Point) (held : Finset Point) (span : Point→Set ℝ)
    (live : a ∈ held)
    (new_ : a ∈ UpperChain (S.erase p)) (miss : ¬activity (S.erase p) a⊆span a) :
    a ∈ (vertexFinset S).filter (fun q => q≠p ∧ ¬activity (S.erase p) q⊆span q) ∨
      a ∈ resurfacingMoves S held p span := by
  have v := mem_upperChain.mp new_
  by_cases old : a ∈ vertexFinset S
  · exact .inl (mem_filter.mpr ⟨old,(mem_erase.mp (upperVertices_subset _ v)).1,miss⟩)
  · exact .inr ((resurfacing_mem ..).mpr ⟨mem_vertexFinset.mpr v,old,live,miss⟩)

end DCH.IntervalTree.Maintenance
