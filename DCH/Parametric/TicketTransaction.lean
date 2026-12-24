module

public import DCH.Parametric.TicketSupport
public import DCH.IntervalTree.ExternalErase
import Mathlib.Tactic

/-! Exact read support of a physical interval-tree transaction. The old
decoder and ticket lookup may be extended unrestrictedly off the named
handles and input arcs. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Sentinels Install
open scoped Classical
variable {H : Type} {D : ℕ→ℕ} {point next : ℕ→Point} {tag tag' : Point→ℕ}

theorem insertKey_congr {g A} (hp : VerticalHeap H D) (s : Mutable H) (v : Sound hp point g A s)
    (agree : BucketMemory.Agrees point next s.db) (x : ℝ) : insertKey hp g point s x=insertKey hp g next s x := by
  simp only [insertKey,BucketMemory.splits_congr hp s.bounds s.db v.store agree _]

theorem keys_congr {g A} (hg : 2≤g) (hp : VerticalHeap H D) (s : Mutable H) (v : Sound hp point g A s)
    (pool : Finset ℕ) (inside : s.Within pool) (agree : ∀ i∈pool,point i=next i) (xs : List ℝ) :
    keys hp g point s xs=keys hp g next s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have one := insertKey_congr hp s v (fun i u m => agree i (inside i u m)) x
    obtain ⟨ok,scope_,_⟩ := insertKey_sound hg hp point s v pool inside x
    simp only [keys,←one,ih _ ok scope_]

theorem writeAll_congr {g A} (hp : VerticalHeap H D) (s : Mutable H) (v : Sound hp point g A s)
    (pool : Finset ℕ) (inside : s.Within pool) (inj : Set.InjOn point pool) (agree : ∀ i∈pool,point i=next i)
    (edits : List Edit) (handles : ∀ e∈edits,e.1∈pool) (good : ∀ e∈edits,∀ t,e.2=some t → t.Good s) :
    writeAll hp point s edits=writeAll hp next s edits := by
  induction edits generalizing s A with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,d⟩ := e
    have enrolled := handles _ List.mem_cons_self
    have unique k (live : s.db.links.actual.owner k≠none) (eq : point k=point i) : k=i := by
      obtain ⟨u,m⟩ := Option.ne_none_iff_exists'.mp live;exact inj (inside k u m) enrolled eq
    have one : write hp point s i d=write hp next s i d := by
      simp only [write,BucketMemory.changeLine_congr hp s.extents s.db v.store v.distinct
        (fun k u m => agree k (inside k u m)) i (agree i enrolled) unique _]
    have rest := ih _ (write_sound hp point s v i unique d (good _ List.mem_cons_self))
      (write_within hp point s v pool inside i enrolled inj d)
      (fun e m => handles e (List.mem_cons_of_mem _ m)) (fun e m => good e (List.mem_cons_of_mem _ m))
    simp only [writeAll,←one,rest]

theorem writeReports_congr {g A} (hp : VerticalHeap H D) (s : Mutable H) (v : Sound hp point g A s)
    (pool : Finset ℕ) (inside : s.Within pool) (inj : Set.InjOn point pool) (agree : ∀ i∈pool,point i=next i)
    (rs : List Payload) (tags : ∀ r∈rs,∀ a∈r.arcs,tag a.point=tag' a.point)
    (allow : ∀ r∈rs,∀ a∈r.arcs,tag a.point∈pool) (geo : ∀ r∈rs,∃ S,r.Good S)
    (present : ∀ r∈rs,encode r.range.lo∈s.endpoints.root.forget.keys ∧ encode r.range.hi∈s.endpoints.root.forget.keys) :
    writeReports hp point tag s rs=writeReports hp next tag' s rs := by
  induction rs generalizing s A with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨S,spec⟩ := geo r List.mem_cons_self
    have inp := present r List.mem_cons_self
    have fit (a) (m : a∈r.arcs) : r.range.lo≤a.lo ∧ a.lo≤a.hi ∧ a.hi≤r.range.hi := by
      obtain ⟨lo,aw,hi,_⟩ := spec.arcs_ok a m;exact ⟨(min_le_left ..).trans lo,aw.le,hi⟩
    obtain ⟨u,home,ok,kept,tree,_⟩ := writeChunk_sound hp point tag s v pool inside inj r.range r.arcs
      (allow _ List.mem_cons_self) fit inp.1 inp.2
    obtain ⟨u',loc,owns,_,_⟩ := location_ok s v.tree v.fields _ _ (strict.monotone r.range.sorted) inp.1 inp.2
    obtain rfl := Option.some.inj (home.symm.trans loc)
    have sameEdits : blockEdits tag r.range u r.arcs=blockEdits tag' r.range u r.arcs := by
      apply List.map_congr_left;intro a m;rw [tags _ List.mem_cons_self a m]
    have one : writeChunk hp point tag s r.range r.arcs=writeChunk hp next tag' s r.range r.arcs := by
      have eq := writeAll_congr hp s v pool inside inj agree (blockEdits tag r.range u r.arcs)
        (fun e m => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m;exact allow r List.mem_cons_self a ha)
        (fun e m t eq => by
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m;obtain rfl := Option.some.inj eq
          obtain ⟨lo,mid,hi⟩ := fit a ha;exact ⟨strict.monotone lo,strict.monotone mid,strict.monotone hi,owns⟩)
      simp only [writeChunk,home,←sameEdits,eq]
    have rest := ih _ ok kept (fun t m => tags t (List.mem_cons_of_mem _ m))
      (fun t m => allow t (List.mem_cons_of_mem _ m)) (fun t m => geo t (List.mem_cons_of_mem _ m))
      (fun t m => by rw [tree];exact present t (List.mem_cons_of_mem _ m))
    simp only [writeReports,←one,rest]

theorem transact_congr {g A} (hg : 2≤g) (hp : VerticalHeap H D) (s : Mutable H) (v : Sound hp point g A s)
    (pool : Finset ℕ) (inside : s.Within pool) (inj : Set.InjOn point pool) (agree : ∀ i∈pool,point i=next i)
    (ids : List ℕ) (rs : List Payload) (old : ∀ i∈ids,i∈pool) (tags : ∀ r∈rs,∀ a∈r.arcs,tag a.point=tag' a.point)
    (allow : ∀ r∈rs,∀ a∈r.arcs,tag a.point∈pool) (geo : ∀ r∈rs,∃ S,r.Good S) :
    transact hp point tag g s ids rs=transact hp next tag' g s ids rs := by
  let mid := (keys hp g point s (endpointStream rs)).ret
  have first := keys_congr hg hp s v pool inside agree (endpointStream rs)
  obtain ⟨ok,kept,present,_,_⟩ := keys_sound hg hp point s v pool inside (endpointStream rs)
  have handles (e) (m : e∈retiredRows ids) : e.1∈pool := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m; exact old _ hi
  have correct (e) (m : e∈retiredRows ids) (t) (h : e.2=some t) : t.Good mid := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m; contradiction
  have second := writeAll_congr hp mid ok pool kept inj agree (retiredRows ids) handles correct
  obtain ⟨two,scope,tree,_⟩ := writeAll_sound hp point mid ok pool kept inj (retiredRows ids) handles correct
  have last := writeReports_congr hp _ two pool scope inj agree rs tags allow geo (fun r m => by
    rw [tree];exact ⟨(present _).mpr (.inl (List.mem_flatMap.mpr ⟨r,m,List.mem_cons_self⟩)),
      (present _).mpr (.inl (List.mem_flatMap.mpr ⟨r,m,by simp⟩))⟩)
  dsimp only [mid] at second last
  simp only [transact,←first,←second,last]

theorem discard_congr (hp : VerticalHeap H D) (s : Mutable H) (i : ℕ) (eq : point i=next i) :
    discard hp point s i=discard hp next s i := by simp only [discard,BucketMemory.erase_congr hp s.db i eq]

end DCH.IntervalTree.Maintenance
