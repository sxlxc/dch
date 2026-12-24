module

public import DCH.IntervalTree.ProtectedSpan
import Mathlib.Tactic

/-! The witness pledge through a complete promotion or deletion. The
same proof bounds a failed physical span test at any prefix of the
reported line writes by the span at the beginning of the update. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Sentinels
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem writeAll_append (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (a b : List Edit) :
    (writeAll hp point s (a++b)).ret=(writeAll hp point (writeAll hp point s a).ret b).ret := by
  induction a generalizing s with
  | nil => rfl
  | cons e es ih => exact ih _

theorem reports_run (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable H) (rs : List Payload) :
    (writeReports hp point tag s rs).ret=(writeAll hp point s (rs.flatMap (resolve s tag))).ret := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    let first := (writeChunk hp point tag s r.range r.arcs).ret
    have noChange := (report_fields hp point tag s r).1
    change first.endpoints=s.endpoints at noChange
    have where_ : resolve first tag=resolve s tag := by funext t; simp [resolve,location,noChange]
    change (writeReports hp point tag first rs).ret=_
    rw [ih,where_,List.flatMap_cons,writeAll_append]
    have eq : first=(writeAll hp point s (resolve s tag r)).ret := by
      cases hit : (location s (encode r.range.lo) (encode r.range.hi)).ret <;> simp [first,writeChunk,resolve,hit,writeAll]
    rw [eq]

theorem transact_run (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (g : ℕ) (s : Mutable H)
    (retired : List ℕ) (born : List Payload) :
    let mid := (keys hp g point s (endpointStream born)).ret
    (transact hp point tag g s retired born).ret=(writeAll hp point mid (retiredRows retired++born.flatMap (resolve mid tag))).ret := by
  let mid := (keys hp g point s (endpointStream born)).ret
  let first := (writeAll hp point mid (retiredRows retired)).ret
  have tree : first.endpoints=mid.endpoints := (writes_fields ..).1
  have where_ : resolve first tag=resolve mid tag := by funext r; simp [resolve,location,tree]
  change (writeReports hp point tag first born).ret=_
  rw [reports_run,where_,writeAll_append]

theorem resolved_valid {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool)
    (gone : List ℕ) (rs : List Payload) (old : ∀ i ∈ gone,i ∈ pool) (new_ : ∀ r ∈ rs, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (geo : ∀ r ∈ rs, ∃ B,r.Good B) :
    let mid := (keys hp g point s (endpointStream rs)).ret
    let es := retiredRows gone++rs.flatMap (resolve mid tag)
    (∀ e ∈ es, e.1 ∈ pool) ∧ (∀ e ∈ es, ∀ t, e.2=some t → t.Good mid) ∧
      ∀ e ∈ es, e.2≠none → e.1 ∈ reportHandles tag rs := by
  let mid := (keys hp g point s (endpointStream rs)).ret
  obtain ⟨ready,_,ks,_,_⟩ := keys_sound hg hp point s v pool scope (endpointStream rs)
  have row (r) (hr : r ∈ rs) := resolve_eq mid ready.tree ready.fields tag r
    ⟨(ks _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)),(ks _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))⟩
  have source (e) (mem : e ∈ rs.flatMap (resolve mid tag)) :
      e.1 ∈ pool ∧ (∀ t, e.2=some t → t.Good mid) ∧ e.1 ∈ reportHandles tag rs := by
    obtain ⟨r,hr,inR⟩ := List.mem_flatMap.mp mem
    obtain ⟨u,loc,owned⟩ := row r hr; rw [loc] at inR
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp inR
    obtain ⟨B,correct⟩ := geo r hr
    have ⟨l,order,h,_⟩ := correct.arcs_ok a ha
    refine ⟨new_ r hr a ha,fun t eq => (Option.some.inj eq) ▸ ?_,mem_reportHandles.mpr ⟨_,r,hr,a,ha,rfl,rfl⟩⟩
    exact ⟨strict.monotone ((min_le_left ..).trans l),strict.monotone order.le,strict.monotone h,owned⟩
  refine ⟨fun e he => ?_,fun e he t ht => ?_,fun e he ht => ?_⟩ <;>
    rcases List.mem_append.mp he with goneMem|newMem
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp goneMem; exact old i hi
  · exact (source e newMem).1
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp goneMem; contradiction
  · exact (source e newMem).2.1 t ht
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp goneMem; contradiction
  · exact (source e newMem).2.2

theorem transact_pledge {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (gone : List ℕ) (rs : List Payload) (old : ∀ i ∈ gone,i ∈ pool) (new_ : ∀ r ∈ rs, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (geo : ∀ r ∈ rs, ∃ B,r.Good B) (i : ℕ) (off : i ∉ reportHandles tag rs) :
    let mid := (keys hp g point s (endpointStream rs)).ret
    let es := retiredRows gone++rs.flatMap (resolve mid tag)
    Kept s (transact hp point tag g s gone rs).ret A (afterActivity A es) i := by
  let mid := (keys hp g point s (endpointStream rs)).ret
  let es := retiredRows gone++rs.flatMap (resolve mid tag)
  obtain ⟨ready,scope',_,_,_⟩ := keys_sound hg hp point s v pool scope (endpointStream rs)
  have ⟨reg,good,mentioned⟩ := resolved_valid hg hp point tag s v pool scope gone rs old new_ geo
  have keep := writes_pledge hp point mid ready pool scope' inj es reg good i (fun e he => by
    by_cases eq : i=e.1
    · exact .inr (by_contra (fun h => off (eq ▸ mentioned e he h)))
    · exact .inl eq)
  rw [transact_run]
  exact (keys_pledge hg hp point s v pool scope _ i).trans keep

end DCH.IntervalTree.Maintenance
