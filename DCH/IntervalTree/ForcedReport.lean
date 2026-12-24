module

public import DCH.IntervalTree.PhysicalWitness
import Mathlib.Tactic

/-! Count the forced deletions actually triggered by writes. Every
charge is tested in its intermediate mutable state. Each line is tested
at most once in the publication phase. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Sentinels Envelope Ledger Finset
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

def failedRows (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) : List Edit → List ℕ
  | [] => []
  | (i,d)::es =>
    let out := (write hp point s i d).ret
    if BucketMemory.forced s.extents (s.db.links.actual.owner i) (d.map Target.placement)
      then i::failedRows hp point out es else failedRows hp point out es

theorem failures_subset (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (es : List Edit) :
    (failedRows hp point s es).Sublist (es.map Prod.fst) := by
  induction es generalizing s with
  | nil => exact .slnil
  | cons e xs ih =>
    obtain ⟨i,d⟩ := e
    simp only [failedRows,List.map_cons]; split_ifs
    · exact (ih _).cons_cons _
    · exact (ih _).cons _

theorem failure_position (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (es : List Edit)
    (i : ℕ) (mem : i ∈ failedRows hp point s es) :
    ∃ pre d tail, es=pre++(i,d)::tail ∧
      let now := (writeAll hp point s pre).ret
      BucketMemory.forced now.extents (now.db.links.actual.owner i) (d.map Target.placement) := by
  induction es generalizing s with
  | nil => contradiction
  | cons e xs ih =>
    obtain ⟨k,v⟩ := e
    let mid := (write hp point s k v).ret
    have later (occur : i ∈ failedRows hp point mid xs) := ih mid occur
    simp only [failedRows] at mem; split_ifs at mem with yes
    · rcases List.mem_cons.mp mem with rfl|tail
      · exact ⟨[],v,xs,rfl,yes⟩
      · obtain ⟨a,d,b,eq,hit⟩ := later tail; exact ⟨(k,v)::a,d,b,congrArg (_::·) eq,hit⟩
    · obtain ⟨a,d,b,eq,hit⟩ := later mem; exact ⟨(k,v)::a,d,b,congrArg (_::·) eq,hit⟩

theorem resolve_keys {g} (s : Mutable H) (v : s.endpoints.Valid g) (fields : s.Valid) (tag : Point→ℕ) (rs : List Payload)
    (present : ∀ r ∈ rs, encode r.range.lo ∈ s.endpoints.root.forget.keys ∧ encode r.range.hi ∈ s.endpoints.root.forget.keys) :
    (rs.flatMap (resolve s tag)).map Prod.fst=reportHandles tag rs := by
  simp only [List.map_flatMap,reportHandles]
  apply List.flatMap_congr
  intro r hr; obtain ⟨u,where_,_⟩ := resolve_eq s v fields tag r (present r hr)
  rw [where_]; simp [blockEdits,List.map_map,Function.comp_def]

def tested (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (g : ℕ) (s : Mutable H) (gone : List ℕ) (rs : List Payload) :=
  let mid := (keys hp g point s (endpointStream rs)).ret
  let clean := (writeAll hp point mid (retiredRows gone)).ret
  failedRows hp point clean (rs.flatMap (resolve mid tag))

theorem traced_failures {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (gone : List ℕ) (rs : List Payload) (old : ∀ i ∈ gone,i ∈ pool) (new_ : ∀ r ∈ rs, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (S : Finset Point) (geo : ∀ r ∈ rs,r.Good S) (simple : (reportHandles tag rs).Nodup) :
    let failed := tested hp point tag g s gone rs
    failed.Nodup ∧ ∀ i ∈ failed, ∃ r ∈ rs, ∃ a ∈ r.arcs, tag a.point=i ∧ s.db.links.actual.owner i≠none ∧ ¬activity S a.point⊆pledge s A i := by
  let mid := (keys hp g point s (endpointStream rs)).ret
  let drop := retiredRows gone
  let ws := rs.flatMap (resolve mid tag)
  let clean := (writeAll hp point mid drop).ret
  obtain ⟨mv,_,keys_,_,_⟩ := keys_sound hg hp point s v pool scope (endpointStream rs)
  have present (r) (hr : r ∈ rs) := And.intro ((keys_ _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩)))
    ((keys_ _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _ List.mem_cons_self⟩)))
  have ids : ws.map Prod.fst=reportHandles tag rs := resolve_keys mid mv.tree mv.fields tag rs present
  have distinct : (ws.map Prod.fst).Nodup := ids ▸ simple
  refine ⟨distinct.sublist (failures_subset hp point clean ws),?_⟩
  intro i mem
  obtain ⟨pre,d,tail,eq,failed⟩ := failure_position hp point clean ws i mem
  have contained : (i,d) ∈ ws := eq ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨r,hr,seen⟩ := List.mem_flatMap.mp contained
  obtain ⟨u,atU,_⟩ := resolve_eq mid mv.tree mv.fields tag r (present r hr); rw [atU] at seen
  obtain ⟨a,ha,row⟩ := List.mem_map.mp seen
  have ticket := (Prod.mk.inj row).1
  have kind := (Prod.mk.inj row).2
  have absent : i ∉ pre.map Prod.fst := by
    rw [eq,List.map_append,List.map_cons] at distinct
    exact fun hit => distinct.disjoint hit List.mem_cons_self
  have safe (e) (inPre : e ∈ drop++pre) : i≠e.1 ∨ e.2=none := by
    rcases List.mem_append.mp inPre with retired|earlier
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp retired; exact .inr rfl
    · exact .inl (fun aliasEq => absent (aliasEq ▸ List.mem_map_of_mem earlier))
  have same : drop++ws=drop++pre++(i,d)::tail := by rw [eq,List.append_assoc]
  have now : (writeAll hp point mid (drop++pre)).ret=(writeAll hp point clean pre).ret := writeAll_append ..
  have bad : BucketMemory.forced (writeAll hp point mid (drop++pre)).ret.extents
      ((writeAll hp point mid (drop++pre)).ret.db.links.actual.owner i) (some ⟨u,a.lo,a.hi⟩) := by
    rw [now]; rw [←kind] at failed; exact failed
  exact ⟨r,hr,a,ha,ticket,prefix_failure hg hp point tag s v pool scope inj gone rs old new_ (fun r hr => ⟨S,geo r hr⟩)
    i (drop++pre) ((i,d)::tail) r S (geo r hr) a ha u safe same bad⟩

end DCH.IntervalTree.Maintenance
