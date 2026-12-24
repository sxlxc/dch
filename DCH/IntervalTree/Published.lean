module

public import DCH.IntervalTree.DynamicSeed
import Mathlib.Tactic

/-! The canonical interval-table projection of a physical transaction.
The report frame records every unchanged line, including the neighbors
at the boundary of a local deletion patch. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Sentinels
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

abbrev Record := (ℝ × ℝ) × Set ℝ

def Payload.row (r : Payload) (a : Arc) : Record :=
  ((encode r.range.lo,encode r.range.hi),Icc (encode a.lo) (encode a.hi))

def mentions (tag : Point → ℕ) (rs : List Payload) (i : ℕ) (q : Record) :=
  ∃ r ∈ rs, ∃ a ∈ r.arcs, tag a.point=i ∧ r.row a=q

theorem mentions_append (tag : Point→ℕ) (xs ys : List Payload) (i : ℕ) (q : Record) :
    mentions tag (xs++ys) i q ↔ mentions tag xs i q ∨ mentions tag ys i q := by
  unfold mentions; simp only [List.mem_append]; aesop

def readRecord (homes : ℕ→Option ℕ) (bounds : BucketMemory.Bounds) (A : ℕ→Set ℝ) (i : ℕ) : Option Record :=
  (homes i).map fun _ => (bounds i,A i)

def Published (s : Mutable H) (A : ℕ→Set ℝ) (tag : Point→ℕ) (rs : List Payload) :=
  ∀ i q, readRecord s.db.links.canonical.owner s.bounds A i=some q ↔ mentions tag rs i q

def projection (t : Target) : Record := (t.chunk,activityOf (some t))

theorem projected {c : ℕ→Option ℕ} {b : BucketMemory.Bounds} {A : ℕ→Set ℝ}
    (es : List Edit) (i : ℕ) :
    let result := readRecord (afterHomes c es) (afterBounds b es) (afterActivity A es) i
    (i ∉ es.map Prod.fst ∧ result=readRecord c b A i) ∨ (∃ d, (i,d) ∈ es ∧ result=d.map projection) := by
  rcases last_record i es c b A with ⟨off,h,k,a⟩|⟨d,seen,h,k,a⟩
  · exact .inl ⟨off,by simp [readRecord,h,k,a]⟩
  · exact .inr ⟨d,seen,by cases d <;> simp [readRecord,h,k,a,projection]⟩

def reportHandles (tag : Point→ℕ) (rs : List Payload) := rs.flatMap fun r => r.arcs.map (tag ∘ Arc.point)

theorem mem_reportHandles {tag : Point→ℕ} {rs : List Payload} {i : ℕ} :
    i ∈ reportHandles tag rs ↔ ∃ q, mentions tag rs i q := by
  simp only [reportHandles,List.mem_flatMap,List.mem_map,Function.comp_apply,mentions]
  constructor
  · rintro ⟨r,hr,a,ha,eq⟩; exact ⟨_,r,hr,a,ha,eq,rfl⟩
  · rintro ⟨q,r,hr,a,ha,eq,_⟩; exact ⟨r,hr,a,ha,eq⟩

theorem edit_lookup {g} (s : Mutable H) (tree : s.endpoints.Valid g) (fields : s.Valid) (tag : Point→ℕ) (rs : List Payload)
    (keys_ : ∀ r ∈ rs, encode r.range.lo ∈ s.endpoints.root.forget.keys ∧ encode r.range.hi ∈ s.endpoints.root.forget.keys) :
    let es := rs.flatMap (resolve s tag)
    (∀ i d, (i,d) ∈ es → ∃ t, d=some t ∧ mentions tag rs i (projection t)) ∧
    (∀ i, i ∈ es.map Prod.fst ↔ i ∈ reportHandles tag rs) := by
  have places (r) (hr : r ∈ rs) := resolve_eq s tree fields tag r (keys_ r hr)
  constructor
  · intro i d h
    obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨u,eq,_⟩ := places r hr; rw [eq] at mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
    exact ⟨_,(Prod.mk.inj eq).2.symm,r,hr,a,ha,(Prod.mk.inj eq).1,rfl⟩
  · intro i; constructor
    · intro h
      obtain ⟨⟨_,d⟩,seen,rfl⟩ := List.mem_map.mp h
      obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp seen
      obtain ⟨u,eq,_⟩ := places r hr; rw [eq] at mem
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
      exact mem_reportHandles.mpr ⟨_,r,hr,a,ha,(Prod.mk.inj eq).1,rfl⟩
    · intro h; obtain ⟨_,r,hr,a,ha,eq,rfl⟩ := mem_reportHandles.mp h
      obtain ⟨u,where_,_⟩ := places r hr
      exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨r,hr,by rw [where_]; exact List.mem_map_of_mem (f := fun x : Arc => (tag x.point,some (⟨(encode r.range.lo,encode r.range.hi),⟨u,x.lo,x.hi⟩⟩ : Target))) ha⟩,eq⟩

/-- Replace any named report window in a catalog. Applying the update
requires only the window rows and the freshly generated replacement.
The frame can include every other block. -/
theorem transact_published {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (inside : s.Within pool) (inj : Set.InjOn point pool)
    (frame old born : List Payload) (pub : Published s A tag (frame++old))
    (off : ∀ i ∈ reportHandles tag frame, i ∉ reportHandles tag old)
    (apart : ∀ i ∈ reportHandles tag frame, i ∉ reportHandles tag born)
    (consistent : ∀ i a b, mentions tag born i a → mentions tag born i b → a=b)
    (live : ∀ i ∈ reportHandles tag old, i ∈ pool) (allow : ∀ r ∈ born, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (geo : ∀ r ∈ born, ∃ B, r.Good B) :
    let z := (transact hp point tag g s (reportHandles tag old) born).ret
    ∃ A', Sound hp point g A' z ∧ z.Within pool ∧ Published z A' tag (frame++born) := by
  let m := (keys hp g point s (endpointStream born)).ret
  let c := m.db.links.canonical.owner
  let b := m.bounds
  let drop := retiredRows (reportHandles tag old)
  let put := born.flatMap (resolve m tag)
  let es := drop++put
  let out := (transact hp point tag g s (reportHandles tag old) born).ret
  have ⟨mv,_,ks,cs,bs⟩ := keys_sound hg hp point s v pool inside (endpointStream born)
  have ⟨sound,scope,_,_,homes⟩ := transact_sound hg hp point tag s v pool inside inj _ born live allow geo
  have bounds := transaction_fields hp point tag g s (reportHandles tag old) born
  change out.db.links.canonical.owner=afterHomes c es at homes
  change out.bounds=afterBounds b es at bounds
  have lookup := edit_lookup m mv.tree mv.fields tag born (fun r hr => ⟨(ks _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)),(ks _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))⟩)
  have initial (i) : readRecord c b A i=readRecord s.db.links.canonical.owner s.bounds A i := by
    have no := cs i
    change c i=none ↔ _ at no
    change b=s.bounds at bs
    cases h : c i with
    | none => simp [readRecord,h,no.mp h]
    | some u =>
      obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (fun h' => by have := no.mpr h'; rw [h] at this; contradiction)
      simp [readRecord,h,hk,bs]
  have removed (i q) : readRecord (afterHomes c drop) (afterBounds b drop) (afterActivity A drop) i=some q ↔ mentions tag frame i q := by
    rcases projected (c:=c) (b:=b) (A:=A) drop i with ⟨miss,ret⟩|⟨d,seen,ret⟩
    · have absent : i ∉ reportHandles tag old := by simpa [drop,retiredRows,Function.comp_def] using miss
      rw [ret,initial,pub,mentions_append]; exact or_iff_left (fun h => absent (mem_reportHandles.mpr ⟨q,h⟩))
    · obtain ⟨k,mem,eq⟩ := List.mem_map.mp seen
      have ki : k=i := (Prod.mk.inj eq).1
      have emptyD : d=none := (Prod.mk.inj eq).2.symm
      rw [ret,emptyD]; simp only [Option.map_none,reduceCtorEq,false_iff]
      intro has; exact off i (mem_reportHandles.mpr ⟨q,has⟩) (ki ▸ mem)
  refine ⟨afterActivity A es,sound,scope,?_⟩
  intro i q; rw [mentions_append]
  change readRecord out.db.links.canonical.owner out.bounds (afterActivity A es) i=some q ↔ _
  rw [homes,bounds,(after_append A c drop put).1,(after_append A c drop put).2,bounds_append]
  rcases projected (c:=afterHomes c drop) (b:=afterBounds b drop) (A:=afterActivity A drop) put i with ⟨miss,ret⟩|⟨d,seen,ret⟩
  · rw [ret,removed]; exact (or_iff_left (fun h => miss ((lookup.2 i).mpr (mem_reportHandles.mpr ⟨_,h⟩)))).symm
  · obtain ⟨t,rfl,written⟩ := lookup.1 i d seen
    rw [ret]; simp only [Option.map_some,Option.some.injEq]
    constructor
    · intro eq; exact .inr (eq ▸ written)
    · rintro (kept|new_)
      · exact (apart i (mem_reportHandles.mpr ⟨_,kept⟩) (mem_reportHandles.mpr ⟨_,written⟩)).elim
      · exact consistent _ _ _ written new_

end DCH.IntervalTree.Maintenance
