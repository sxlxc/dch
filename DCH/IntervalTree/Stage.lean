module

public import DCH.IntervalTree.PublicationGeometry
public import DCH.IntervalTree.ExternalErase
import Mathlib.Tactic

/-! A mutable publication stage passes an exact catalog, an owned pool
of external input tickets, and the search-tree invariants from one
dynamic operation to the next. Erasing a permanently deleted input
also removes a retained, superfluous secondary entry. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Sentinels Kinetic
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

structure Stage (g : ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (pool : Finset ℕ) (rs : List Payload) : Prop where
  valid : ∃ A, Sound hp point g A s ∧ Published s A tag rs
  scope : s.Within pool
  bounded : ∀ x ∈ s.endpoints.root.forget.keys, x ∈ Icc (-1) 1

theorem Stage.congr {g hp point tag s pool xs ys} (w : Stage (H:=H) (D:=D) g hp point tag s pool xs)
    (same : ∀ r, r ∈ xs ↔ r ∈ ys) : Stage g hp point tag s pool ys := by
  obtain ⟨A,v,p⟩ := w.valid; exact ⟨⟨A,v,p.congr same⟩,w.scope,w.bounded⟩

theorem Stage.enlarge {g hp point tag s pool xs} (w : Stage (H:=H) (D:=D) g hp point tag s pool xs)
    {all : Finset ℕ} (sub : pool⊆all) : Stage g hp point tag s all xs :=
  ⟨w.valid,fun i k h => sub (w.scope i k h),w.bounded⟩

theorem Stage.start (g : ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (pool : Finset ℕ) :
    Stage g hp point tag (Maintenance.start hp) pool [] := by
  have ⟨v,scope⟩ := start_sound hp point g pool
  exact ⟨⟨_,v,fun _ _ => by simp [readRecord,mentions,Maintenance.start,BucketMemory.empty,Registry.empty,Incidence.empty]⟩,scope,by intro x m; contradiction⟩

theorem Stage.replace {g hp point tag s pool} (hg : 2≤g) (frame old born : List Payload)
    (w : Stage (H:=H) (D:=D) g hp point tag s pool (frame++old))
    (inj : Set.InjOn point pool) (pre : (reportHandles tag (frame++old)).Nodup) (post : (reportHandles tag (frame++born)).Nodup)
    (live : ∀ i ∈ reportHandles tag old, i ∈ pool) (allow : ∀ r ∈ born, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (geo : ∀ r ∈ born, ∃ B, r.Good B) :
    Stage g hp point tag (transact hp point tag g s (reportHandles tag old) born).ret pool (frame++born) := by
  obtain ⟨A,v,pub⟩ := w.valid
  rw [handles_append] at pre post
  have ⟨A',valid,scope,pub'⟩ := transact_published hg hp point tag s v pool w.scope inj frame old born pub
    (fun _ hit => pre.disjoint hit) (fun _ hit => post.disjoint hit) (reports_consistent (List.nodup_append'.mp post).2.1) live allow geo
  have ⟨_,_,keys_,_,_⟩ := keys_sound hg hp point s v pool w.scope (endpointStream born)
  have tree := (transact_sound hg hp point tag s v pool w.scope inj _ born live allow geo).2.2.1
  refine ⟨⟨_,valid,pub'⟩,scope,?_⟩
  intro x hx
  rw [tree] at hx; rcases (keys_ x).mp hx with reported|previous
  · obtain ⟨r,_,hit⟩ := List.mem_flatMap.mp reported
    rcases List.mem_cons.mp hit with rfl|hit
    · exact encode_bounded _
    · obtain rfl := List.mem_singleton.mp hit; exact encode_bounded _
  · exact w.bounded x previous

theorem Stage.discard {g hp point tag s pool rs} (w : Stage (H:=H) (D:=D) g hp point tag s pool rs) (i : ℕ)
    (off : i ∉ reportHandles tag rs) :
    Stage g hp point tag (Maintenance.discard hp point s i).ret (pool.erase i) rs := by
  obtain ⟨A,v,pub⟩ := w.valid
  have hidden : s.db.links.canonical.owner i=none := by
    by_contra ne; obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp ne
    exact off (mem_reportHandles.mpr ⟨(s.bounds i,A i),(pub i _).mp (by simp [readRecord,hu])⟩)
  have ⟨ok,canonical,actual⟩ := discard_sound hp point s v i hidden
  refine ⟨⟨A,ok,?_⟩,?_,w.bounded⟩
  · intro k q; unfold readRecord; rw [canonical]; exact pub k q
  · intro k u kept
    rw [actual] at kept
    by_cases eq : k=i
    · subst k; simp at kept
    · rw [Function.update_of_ne eq] at kept; exact Finset.mem_erase.mpr ⟨eq,w.scope k u kept⟩

theorem Stage.queries {j hp point tag s bs parts} (w : Stage (H:=H) (D:=D) (degree j) hp point tag s
    ((bs.biUnion id).image tag) (catalogs (catalogsOf (h:=chunkSize j) bs parts)))
    (tickets : ∀ p ∈ bs.biUnion id, point (tag p)=p) :
    ∃ A, Rep j hp point bs A s.toState := by
  obtain ⟨A,v,pub⟩ := w.valid; exact ⟨A,published_rep hp point tag bs parts s v w.scope tickets w.bounded pub⟩

theorem Stage.build {g} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (pool : Finset ℕ) (rs : List Payload) (inj : Set.InjOn point pool) (simple : (reportHandles tag rs).Nodup)
    (allow : ∀ r ∈ rs, ∀ a ∈ r.arcs, tag a.point ∈ pool) (geo : ∀ r ∈ rs, ∃ B, r.Good B) :
    Stage g hp point tag (transact hp point tag g (Maintenance.start hp) [] rs).ret pool rs := by
  simpa [reportHandles] using Stage.replace hg [] [] rs (Stage.start g hp point tag pool) inj (by simp [reportHandles]) (by simpa using simple)
    (by simp [reportHandles]) allow geo

end DCH.IntervalTree.Maintenance
