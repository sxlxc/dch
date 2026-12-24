module

public import DCH.IntervalTree.WriteBounds
import Mathlib.Tactic

/-! Build the mutable interval-tree representation from a family of
actual chunk catalogs. Each live line's ticket is supplied by its input
record. Every subsequent edit can use the same resident-address state. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Kinetic Set Sentinels Envelope
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def catalogs (chunks : List (List (List Point))) : List Payload :=
  chunks.flatMap fun cs => (describe none none cs).ret

def catalogsOf {h} (bs : Finset (Finset Point)) (part : ∀ B, Maintained.Partition B h) :=
  bs.toList.map (fun B => (part B).chunks)

theorem catalogs_spec {h} (bs : Finset (Finset Point)) (part : ∀ B,Maintained.Partition B h) :
    let rs := catalogs (catalogsOf bs part)
    (∀ r ∈ rs, ∃ B ∈ bs, r.Good B ∧ r.chunk.asChunk ∈ Maintained.pieces (part B).chunks) ∧
    ∀ B ∈ bs, ∀ p ∈ UpperChain B, ∃ r ∈ rs, ∃ a ∈ r.arcs, a.point=p ∧ r.Good B := by
  have spec (B) := describe_ok [] [] (part B).chunks B (by simpa using (part B).sequence.symm)
    (fun c hc => List.ne_nil_of_length_pos ((part B).packed c hc).1)
  have locate (r : Payload) : r ∈ catalogs (catalogsOf bs part) ↔ ∃ B ∈ bs, r ∈ (describe none none (part B).chunks).ret := by
    simp [catalogs,catalogsOf]
  refine ⟨fun r hr => ?_,?_⟩
  · obtain ⟨B,mem,seen⟩ := (locate r).mp hr
    have valid := (spec B).2.1 r seen
    exact ⟨B,mem,valid,r.piece (part B) valid ((spec B).1 ▸ List.mem_map_of_mem seen)⟩
  · intro B hB p hp
    rw [←(part B).sequence,←(spec B).1,List.mem_flatten] at hp
    obtain ⟨xs,raw,present⟩ := hp
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp raw
    have valid := (spec B).2.1 r seen
    rw [←valid.lines] at present
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp present
    exact ⟨r,(locate r).mpr ⟨B,hB,seen⟩,a,ha,eq,valid⟩

def buildEpoch (hp : VerticalHeap H D) (g : ℕ) (point : ℕ → Point) (tag : Point → ℕ) (chunks : List (List (List Point))) : TimeM ℕ (Mutable H) :=
  let rs := catalogs chunks
  let out := transact hp point tag g (start hp) [] rs
  ⟨out.ret,out.time+((chunks.map (fun cs => 17*cs.flatten.length+1)).sum+rs.length)⟩

theorem seeded {j : ℕ} (hj : 256≤j) (hp : VerticalHeap H D) (bs : Finset (Finset Point))
    (parts : ∀ B, Maintained.Partition B (chunkSize j)) (disjoint : (↑bs : Set (Finset Point)).Pairwise Disjoint)
    (point : ℕ → Point) (tag : Point → ℕ) (tickets : ∀ p ∈ bs.biUnion id, point (tag p)=p) :
    let s := (buildEpoch hp (degree j) point tag (catalogsOf bs parts)).ret
    ∃ active, Rep j hp point bs active s.toState ∧ Sound hp point (degree j) active s := by
  let S := bs.biUnion id
  let pool := S.image tag
  let rs := catalogs (catalogsOf bs parts)
  let mid := (keys hp (degree j) point (start hp) (endpointStream rs)).ret
  let edits := rs.flatMap (resolve mid tag)
  let out := (buildEpoch hp (degree j) point tag (catalogsOf bs parts)).ret
  let A := afterActivity (fun _ => ∅) edits
  have source := (catalogs_spec bs parts).1
  have inside (r : Payload) (hr : r ∈ rs) (a : Arc) (ha : a ∈ r.arcs) : a.point ∈ S := by
    obtain ⟨B,hB,v,piece⟩ := source r hr
    have line : a.point ∈ r.chunk.lines := v.lines ▸ List.mem_map_of_mem ha
    have chain := (Maintained.member_iff (parts B) a.point).mp ⟨r.chunk.asChunk,piece,List.mem_toFinset.mpr line⟩
    exact Finset.mem_biUnion.mpr ⟨_,hB,upperVertices_subset _ (mem_upperChain.mp chain)⟩
  have unique : Set.InjOn point pool := by
    rintro i hi k hk eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hk
    rw [tickets _ ha,tickets _ hb] at eq; exact congrArg tag eq
  have hg := (epoch_parameters hj).1
  have ⟨init,empty⟩ := start_sound hp point (degree j) pool
  have ⟨ready,_,keys_,no,_⟩ := keys_sound hg hp point (start hp) init pool empty (endpointStream rs)
  have ⟨sound,scope,tree,fields,homes⟩ := transact_sound hg hp point tag (start hp) init pool empty unique [] rs
    (by simp) (fun r hr a ha => Finset.mem_image_of_mem _ (inside r hr a ha)) (fun r hr => by obtain ⟨B,_,v,_⟩ := source r hr; exact ⟨B,v⟩)
  change Sound hp point (degree j) A out at sound
  change out.db.links.canonical.owner=afterHomes mid.db.links.canonical.owner edits at homes
  have bounds : out.bounds=afterBounds mid.bounds edits := transaction_fields hp point tag _ (start hp) [] rs
  have absent (i) : mid.db.links.canonical.owner i=none := (no i).mpr rfl
  have loc (r) (hr : r ∈ rs) : ∃ u, resolve mid tag r=blockEdits tag r.range u r.arcs := by
    obtain ⟨u,eq,_⟩ := resolve_eq mid ready.tree ready.fields tag r
      ⟨(keys_ _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)),(keys_ _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))⟩
    exact ⟨u,eq⟩
  have memEdit (i) (d) (he : (i,d) ∈ edits) :
      ∃ r ∈ rs, ∃ a ∈ r.arcs, tag a.point=i ∧ ∃ u, d=some ⟨(encode r.range.lo,encode r.range.hi),⟨u,a.lo,a.hi⟩⟩ := by
    obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨u,eq⟩ := loc r hr; rw [eq] at mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
    exact ⟨r,hr,a,ha,(Prod.mk.inj eq).1,u,(Prod.mk.inj eq).2.symm⟩
  have live (i u) (held : out.db.links.actual.owner i=some u) : point i ∈ S := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (scope _ _ held); rwa [tickets _ hp]
  have member (i u) (held : out.db.links.canonical.owner i=some u) :
      ∃ B ∈ bs, ∃ c ∈ Maintained.pieces (parts B).chunks, point i ∈ c.lines ∧ out.bounds i=(encode c.range.lo,encode c.range.hi) := by
    rcases last_record i edits mid.db.links.canonical.owner mid.bounds (fun _ => ∅) with ⟨_,old,_⟩|⟨d,mem,_,interval,_⟩
    · rw [homes,old,absent] at held; contradiction
    · obtain ⟨r,hr,a,ha,denote,u,rfl⟩ := memEdit i d mem
      obtain ⟨B,hB,v,piece⟩ := source r hr
      have eq : point i=a.point := denote ▸ tickets _ (inside r hr a ha)
      exact ⟨B,hB,r.chunk.asChunk,piece,by rw [eq]; exact List.mem_toFinset.mpr (v.lines ▸ List.mem_map_of_mem ha),
        (congrFun bounds i).trans interval⟩
  refine ⟨A,⟨sound.tree,?_,sound.store,sound.homes,?_,⟨parts,member⟩,sound.dense,live,sound.cover,?_⟩,sound⟩
  · intro x hx; rw [show out.endpoints=mid.endpoints from tree] at hx
    rcases (keys_ x).mp hx with registered|impossible
    · obtain ⟨r,_,m⟩ := List.mem_flatMap.mp registered
      rcases List.mem_cons.mp m with rfl|m
      · exact encode_bounded _
      · obtain rfl := List.mem_singleton.mp m; exact encode_bounded _
    · contradiction
  · intro i k holdA holdB eq
    have known {a} (ha : out.db.links.canonical.owner a≠none) : a ∈ pool := by
      obtain ⟨u,kept⟩ := Option.ne_none_iff_exists'.mp ha
      rcases last_record a edits mid.db.links.canonical.owner mid.bounds (fun _ => ∅) with ⟨_,old,_⟩|⟨d,mem,_⟩
      · rw [homes,old,absent] at kept; contradiction
      · obtain ⟨r,hr,v,hv,denote,_⟩ := memEdit a d mem
        exact denote ▸ Finset.mem_image_of_mem _ (inside r hr v hv)
    exact unique (known holdA) (known holdB) eq
  · intro B hB p vertex
    obtain ⟨r,hr,a,ha,eq,_⟩ := (catalogs_spec bs parts).2 B hB p vertex
    obtain ⟨u,where_⟩ := loc r hr
    have known : tag p ∈ edits.map Prod.fst := by
      apply List.mem_map.mpr
      refine ⟨(tag a.point,some ⟨(encode r.range.lo,encode r.range.hi),⟨u,a.lo,a.hi⟩⟩),List.mem_flatMap.mpr ⟨r,hr,?_⟩,congrArg tag eq⟩
      rw [where_]; exact List.mem_map_of_mem (f := fun x : Arc => (tag x.point,some (⟨(encode r.range.lo,encode r.range.hi),⟨u,x.lo,x.hi⟩⟩ : Target))) ha
    have coord := tickets p (eq ▸ inside r hr a ha)
    refine ⟨tag p,coord,?_⟩
    rcases last_record (tag p) edits mid.db.links.canonical.owner mid.bounds (fun _ => ∅) with ⟨off,_⟩|⟨d,mem,_,_,act⟩
    · exact (off known).elim
    · obtain ⟨w,hw,z,hz,tagEq,k,rfl⟩ := memEdit _ _ mem
      have zp : z.point=p := (tickets _ (inside w hw z hz)).symm.trans ((congrArg point tagEq).trans coord)
      obtain ⟨C,hC,ok,piece⟩ := source w hw
      have inC := (Maintained.member_iff (parts C) z.point).mp ⟨w.chunk.asChunk,piece,List.mem_toFinset.mpr (ok.lines ▸ List.mem_map_of_mem hz)⟩
      have inB := upperVertices_subset _ (mem_upperChain.mp vertex)
      have same : C=B := by
        by_contra ne; exact Finset.disjoint_left.mp (disjoint hC hB ne) (zp ▸ upperVertices_subset _ (mem_upperChain.mp inC)) inB
      rintro y ⟨x,hx,rfl⟩
      rw [show A (tag p)=_ from act]
      have arc := (ok.arcs_ok z hz).2.2.2 x
      rw [zp,same] at arc; obtain ⟨l,r⟩ := arc.mp hx; exact ⟨strict.monotone l,strict.monotone r⟩

end DCH.IntervalTree.Maintenance
