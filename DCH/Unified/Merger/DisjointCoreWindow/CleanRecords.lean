module
public import DCH.Unified.Merger.DisjointCoreWindow.CleanFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing

structure SurvivingIndices (x : Data) (tab : IncidentTable) (p : Loc) (flip : Bool)
    (t : Store R_win 10) (core : Heap) : Prop where
  points : ∀ d, ∀ c ∈ x.cuts d, core.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    core.lookup c.right.cache = some (cutPointRow c.right.point)
  incident : ∀ d, ∀ v ∈ x.lane d, flip = true ∨ v ≠ p →
    ∃ u, u.addr = (tab v).addr ∧ core.lookup u.addr = some (incidentRow u) ∧
      (∀ high i, Origins.get u high = some i ↔
        ∃ z ∈ exterior t x.both, OriginAt z high v ∧ i = z.addr) ∧
      u.hitSites.read.Perm (hitList (exterior t (x.archive (!d))) (x.segment d v))
  shortcut : ∀ d, ∀ c ∈ x.cuts d,
    ∃ before tail, core.lookup c.addr = some (cutRow (scrubCut t c) before tail) ∧
      (scrubCut t c).hitSites.read.Perm (hitList (exterior t (x.archive (!d))) c.edge)

variable {x : Data} {r : ℕ} {h g k w z core : Heap} {base tab : IncidentTable}
  {dead : Finset ℕ} {p : Loc} {flip : Bool} {v t y : Store R_win 10}

theorem detached_point (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (idx : ExteriorIndices x tab v k z) (det : Detached x r z w y)
    {d : Bool} {c : Cut} {u : Loc} (mc : c ∈ x.cuts d) (e : u = c.left ∨ u = c.right) :
    w.lookup u.cache = some (cutPointRow u.point) ∧ OutsideLane x u.cache ∧ tag x tab u.cache = none := by
  obtain ⟨lk,off⟩ := point_after live log mc e
  have mem : u.cache ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨_,Cut.both mc,by rcases e with rfl|rfl <;> simp [Cut.ids]⟩
  obtain ⟨root,nd⟩ := List.nodup_cons.mp live.graph.unique
  have lane : OutsideLane x u.cache := fun m =>
    (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 _ m _ mem rfl
  have away : ¬ ArchiveKey x r u.cache := by
    rintro (eq|m)
    · exact root (List.mem_append_left _ (List.mem_append_right _ (eq ▸ mem)))
    rw [both_eq] at m
    obtain ⟨q,mq,eq⟩ := List.mem_map.mp m
    exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_right _ mem) _
      (List.mem_flatMap.mpr ⟨q,mq,by simp [SiteData.ids]⟩) eq.symm
  have read := (det.same _ (fun m => away (.inl m)) (fun m => away (.inr m))).trans
    ((idx.other _ off).trans lk)
  exact ⟨read,lane,off⟩

theorem surviving_indices (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (idx : ExteriorIndices x tab v k z) (det : Detached x r z w y) (mp : p ∈ x.all)
    (sel : ∀ i, selected t i ↔ selected v i)
    (outside : ∀ i ∈ w, OutsideLane x i → (flip = true ∨ i ≠ (tab p).addr) →
      core.lookup i = w.lookup i) : SurvivingIndices x tab p flip t core := by
  have keep {i} {row : Row} (lk : z.lookup i = some row) (tagged : tag x tab i ≠ none)
      (off : flip = true ∨ i ≠ (tab p).addr) : core.lookup i = some row := by
    obtain ⟨lane,away⟩ := tag_index_off live log tagged
    have rd := (det.same i (fun e => away (.inl e)) (fun e => away (.inr e))).trans lk
    exact (outside i (Finmap.mem_of_lookup_eq_some rd) lane off).trans rd
  have ext (zs : List SiteData) : exterior t zs = exterior v zs := by simp [exterior,sel]
  constructor
  · intro d c mc
    have one {v : Loc} (e : v = c.left ∨ v = c.right) :
        core.lookup v.cache = some (cutPointRow v.point) := by
      obtain ⟨read,lane,off⟩ := detached_point live log idx det mc e
      exact (outside _ (Finmap.mem_of_lookup_eq_some read) lane (.inr (by
        intro eq;rw [eq,tag_incident live log mp] at off;contradiction))).trans read
    exact ⟨one (.inl rfl),one (.inr rfl)⟩
  · intro d u mu ne
    obtain ⟨at_,origins,hits⟩ := idx.incident d u mu
    have rd := keep at_.record (by exact (tag_incident live log (inAll mu)).trans_ne (by simp))
      (ne.imp_right (tag_incident_inj live log (inAll mu) mp))
    rw [ext,ext]
    exact ⟨scrubIncident v (tab u),rfl,rd,origins,hits⟩
  intro d c mc
  obtain ⟨⟨before,tail,_,lk⟩,hits⟩ := idx.shortcut d c mc
  have ct : tag x tab c.addr = some true := by simp [Scrubbing.tag,inCuts mc]
  have ne : c.addr ≠ (tab p).addr := by
    intro e
    rw [e,tag_incident live log mp] at ct
    contradiction
  have eq : scrubCut t c = scrubCut v c := by
    have same : omitSite t = omitSite v := by funext q;cases q <;> simp [omitSite,sel]
    rw [scrubCut,scrubCut,omitHits,omitHits,same]
  rw [eq,ext]
  exact ⟨before,tail,keep lk (by simp [ct]) (.inr ne),hits⟩

theorem surviving_archives (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (idx : ExteriorIndices x tab v k z) (det : Detached x r z w y) (mp : p ∈ x.all)
    (sel : ∀ i, selected t i ↔ selected y i)
    (outside : ∀ i ∈ w, OutsideLane x i → (flip = true ∨ i ≠ (tab p).addr) →
      core.lookup i = w.lookup i) :
    Chains core (exteriorIds t x) ∧
      core.lookup r = some (writeHeads (headerRow x) (exteriorIds t x)) := by
  have keep (i) (m : ArchiveKey x r i) : core.lookup i = w.lookup i := by
    have mem : i ∈ w := by
      rw [← Finmap.mem_keys,det.keys,idx.keys,Finmap.mem_keys]
      exact m.elim (fun e => e.symm ▸ Finmap.mem_of_lookup_eq_some (root_live live log))
        ((of_log live log).mem)
    exact outside i mem (fun n => archive_off live.graph m n rfl)
      (.inr (fun e => log.fresh live _ mp (e ▸ archive_old live.graph m)))
  have ids : exteriorIds t x = exteriorIds y x := by
    funext d
    simp only [exteriorIds,exterior,sel]
  rw [ids]
  refine ⟨⟨fun d => ?_,det.chains.unique⟩,(keep _ (.inl rfl)).trans det.root⟩
  have mem (i) (m : i ∈ exteriorIds y x d) : ArchiveKey x r i := by
    obtain ⟨q,hit,rfl⟩ := List.mem_map.mp m
    exact .inr (member_iff.mpr ⟨d,List.mem_map_of_mem (List.mem_filter.mp hit).1⟩)
  exact ⟨(det.chains.path d).1.move fun i m _ lk => ⟨_,(keep i (mem i m)).trans lk,rfl⟩,
    (det.chains.path d).2.move fun i m _ lk =>
      ⟨_,(keep i (mem i (List.mem_reverse.mp m))).trans lk,rfl⟩⟩

end DCH.Unified.Merger.DisjointCoreWindow
