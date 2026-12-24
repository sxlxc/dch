module

public import DCH.IntervalTree.HiddenPlacement
import Mathlib.Tactic

/-! Execute a boundary update end to end. All reported endpoints are
inserted with the old chunk bounds still in force. The transaction then
retires the indicated line records and installs the reported chunks. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Cslib.Algorithms.Lean Set Sentinels
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def Payload.range (r : Payload) := r.chunk.asChunk.range

def endpointStream (rs : List Payload) := rs.flatMap (fun r => [encode r.range.lo,encode r.range.hi])

def retiredRows (rows : List ℕ) : List Edit := rows.map (fun i => (i,none))

def resolve (s : Mutable H) (tag : Point → ℕ) (r : Payload) : List Edit :=
  ((location s (encode r.range.lo) (encode r.range.hi)).ret).elim [] (fun u => blockEdits tag r.range u r.arcs)

theorem resolve_eq {g} (s : Mutable H) (tree : s.endpoints.Valid g) (fields : s.Valid) (tag : Point → ℕ) (r : Payload)
    (present : encode r.range.lo ∈ s.endpoints.root.forget.keys ∧ encode r.range.hi ∈ s.endpoints.root.forget.keys) :
    ∃ u, resolve s tag r=blockEdits tag r.range u r.arcs ∧ s.endpoints.root.Owns (encode r.range.lo) (encode r.range.hi) u := by
  obtain ⟨u,loc,home,_,_⟩ := location_ok s tree fields _ _ (strict.monotone r.range.sorted) present.1 present.2
  exact ⟨u,by simp [resolve,loc],home⟩

def writeReports (hp : VerticalHeap H D) (point : ℕ → Point) (tag : Point → ℕ) (s : Mutable H) : List Payload → TimeM ℕ (Mutable H)
  | [] => ⟨s,1⟩
  | r::rs =>
    let first := writeChunk hp point tag s r.range r.arcs
    let tail := writeReports hp point tag first.ret rs
    ⟨tail.ret,first.time+tail.time+1⟩

theorem after_append (a : ℕ → Set ℝ) (c : ℕ→Option ℕ) (xs ys : List Edit) :
    afterActivity a (xs++ys)=afterActivity (afterActivity a xs) ys ∧
      afterHomes c (xs++ys)=afterHomes (afterHomes c xs) ys := by
  induction xs generalizing a c with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact ih _ _

theorem writeReports_sound {g a} (hp : VerticalHeap H D) (point : ℕ → Point) (tag : Point → ℕ) (s : Mutable H)
    (v : Sound hp point g a s) (pool : Finset ℕ) (allowed : s.Within pool) (inj : Set.InjOn point pool) (rs : List Payload)
    (registered : ∀ r ∈ rs, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (geo : ∀ r ∈ rs, ∃ S, r.Good S)
    (present : ∀ r ∈ rs, encode r.range.lo ∈ s.endpoints.root.forget.keys ∧ encode r.range.hi ∈ s.endpoints.root.forget.keys) :
    let out := (writeReports hp point tag s rs).ret
    let es := rs.flatMap (resolve s tag)
    Sound hp point g (afterActivity a es) out ∧ out.Within pool ∧ out.endpoints=s.endpoints ∧ out.extents=s.extents ∧
      out.db.links.canonical.owner=afterHomes s.db.links.canonical.owner es := by
  induction rs generalizing s a with
  | nil => exact ⟨v,allowed,rfl,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨S,spec⟩ := geo r List.mem_cons_self
    have inputs := present r List.mem_cons_self
    have lim (a) (mem : a ∈ r.arcs) : r.range.lo≤a.lo ∧ a.lo≤a.hi ∧ a.hi≤r.range.hi := by
      obtain ⟨lo,aw,hi,_⟩ := spec.arcs_ok a mem
      exact ⟨(min_le_left ..).trans lo,aw.le,hi⟩
    obtain ⟨u,home,ok,kept,tree,fields,canon⟩ := writeChunk_sound hp point tag s v pool allowed inj r.range r.arcs
      (registered _ List.mem_cons_self) lim inputs.1 inputs.2
    let m := (writeChunk hp point tag s r.range r.arcs).ret
    have loc : resolve s tag r=blockEdits tag r.range u r.arcs := by simp [resolve,home]
    have resolved : resolve m tag=resolve s tag := by funext t; simp [resolve,location,m,tree]
    have ⟨z,scope,rt,ext,c⟩ := ih m ok kept (fun t ht => registered t (List.mem_cons_of_mem _ ht))
      (fun t ht => geo t (List.mem_cons_of_mem _ ht)) (fun t ht => by rw [show m.endpoints=_ from tree]; exact present t (List.mem_cons_of_mem _ ht))
    rw [resolved] at z c
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [List.flatMap_cons,loc]
    rw [(after_append a s.db.links.canonical.owner (blockEdits tag r.range u r.arcs) (rs.flatMap (resolve s tag))).1,(after_append a s.db.links.canonical.owner (blockEdits tag r.range u r.arcs) (rs.flatMap (resolve s tag))).2]
    exact ⟨z,scope,rt.trans tree,ext.trans fields,c.trans (congrArg (fun h => afterHomes h _) canon)⟩

def transact (hp : VerticalHeap H D) (point : ℕ → Point) (tag : Point → ℕ) (g : ℕ) (s : Mutable H)
    (retire : List ℕ) (rs : List Payload) : TimeM ℕ (Mutable H) :=
  let endpoints := keys hp g point s (endpointStream rs)
  let removal := writeAll hp point endpoints.ret (retiredRows retire)
  let enrolled := writeReports hp point tag removal.ret rs
  ⟨enrolled.ret,4*rs.length+retire.length+endpoints.time+removal.time+enrolled.time+3⟩

theorem transact_sound {g a} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ → Point) (tag : Point → ℕ)
    (s : Mutable H) (v : Sound hp point g a s) (pool : Finset ℕ) (inside : s.Within pool) (injective : Set.InjOn point pool)
    (retire : List ℕ) (rs : List Payload) (live : ∀ i ∈ retire, i ∈ pool)
    (registered : ∀ r ∈ rs, ∀ l ∈ r.arcs, tag l.point ∈ pool) (geo : ∀ r ∈ rs, ∃ S, r.Good S) :
    let mid := (keys hp g point s (endpointStream rs)).ret
    let es := retiredRows retire ++ rs.flatMap (resolve mid tag)
    let out := (transact hp point tag g s retire rs).ret
    Sound hp point g (afterActivity a es) out ∧ out.Within pool ∧ out.endpoints=mid.endpoints ∧ out.extents=mid.extents ∧
      out.db.links.canonical.owner=afterHomes mid.db.links.canonical.owner es := by
  let mid := (keys hp g point s (endpointStream rs)).ret
  obtain ⟨first,kept,present,_,_⟩ := keys_sound hg hp point s v pool inside (endpointStream rs)
  have ⟨two,scope,tree,fields,canon⟩ := writeAll_sound hp point mid first pool kept injective (retiredRows retire)
    (fun _ hm => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm; exact live _ hi)
    (fun _ hm _ hd => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm; contradiction)
  let m := (writeAll hp point mid (retiredRows retire)).ret
  have eq : resolve m tag=resolve mid tag := by funext t; simp [resolve,location,m,tree]
  have ready (r) (hr : r ∈ rs) : encode r.range.lo ∈ m.endpoints.root.forget.keys ∧ encode r.range.hi ∈ m.endpoints.root.forget.keys := by
    rw [show m.endpoints=_ from tree]
    exact ⟨(present _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩)),(present _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))⟩
  obtain ⟨ok,allow,rt,ext,c⟩ := writeReports_sound hp point tag m two pool scope injective rs registered geo ready
  rw [eq] at ok c
  dsimp only
  rw [(after_append a mid.db.links.canonical.owner (retiredRows retire) (rs.flatMap (resolve mid tag))).1,(after_append a mid.db.links.canonical.owner (retiredRows retire) (rs.flatMap (resolve mid tag))).2]
  exact ⟨ok,allow,rt.trans tree,ext.trans fields,c.trans (congrArg (fun h => afterHomes h _) canon)⟩

end DCH.IntervalTree.Maintenance
