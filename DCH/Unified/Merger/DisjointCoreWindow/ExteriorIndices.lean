module
public import DCH.Unified.Merger.DisjointCoreWindow.IndexClean
public import DCH.Unified.Merger.DisjointCore.ViewGraph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing

/-- All reverse indices describe just the surviving archive. The cut and
locator links are unchanged and incident rows keep their four owner slots. -/
structure ExteriorIndices (x : Data) (tab : IncidentTable) (s : Store R_win 10)
    (k w : Heap) : Prop where
  keys : w.keys = k.keys
  other : ∀ i, tag x tab i = none → w.lookup i = k.lookup i
  incident : ∀ d, ∀ v ∈ x.lane d,
    IndexedLoc w v (scrubIncident s (tab v)) ∧
    (∀ high i, Origins.get (scrubIncident s (tab v)) high = some i ↔
      ∃ z ∈ exterior s x.both, OriginAt z high v ∧ i = z.addr) ∧
    (scrubIncident s (tab v)).hitSites.read.Perm
      (hitList (exterior s (x.archive (!d))) (x.segment d v))
  shortcut : ∀ d, ∀ c ∈ x.cuts d,
    (∃ before tail, k.lookup c.addr = some (cutRow c before tail) ∧
      w.lookup c.addr = some (cutRow (scrubCut s c) before tail)) ∧
    (scrubCut s c).hitSites.read.Perm (hitList (exterior s (x.archive (!d))) c.edge)

variable {x : Data} {r : ℕ} {h g k w f : Heap} {a tab : IncidentTable} {dead : Finset ℕ}
  {s y : Store R_win 10} {dest : Targets} {t : Params} {J : Inputs}

theorem exterior_indices (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (cert : Certificate t J x) (legal : J.Legal)
    (walk : Traversed x tab s dest) (out : Scrubbed s y k w (tag x tab) dest) :
    ExteriorIndices x tab s k w := by
  refine ⟨out.keys,out.other,fun d v mv => ?_,fun d c mc => ?_⟩
  · obtain ⟨row,lk,idx,link⟩ := ((log.state live).paths _ (inAll mv)).loc
    have off := tag_lane live log (i:=v.addr) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (inAll mv))))
    have stored := (log.lane live (i:=v.addr) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (inAll mv))))).symm.trans lk
    have exactLink := link.resolve_right (fun blocked => live.clear (inAll mv) ⟨_,stored,blocked⟩)
    exact ⟨⟨⟨_,(out.other _ off).trans lk,idx,exactLink⟩,clean_incident live log walk out mv⟩,
      exterior_origin live log (inAll mv),omitHits_exact s (segment_read live log mv)⟩
  obtain ⟨before,tail,lk⟩ := cut_after live log mc
  exact ⟨⟨before,tail,lk,clean_cut live walk out (cert.directions d) legal mc lk⟩,
    omitHits_exact s (live.hits.shortcut d c mc)⟩

def scrubBeforeSplice : Routine R_win 10 :=
  .seq (win 0) ((FingerTree24Mut.Step.clear (win 4)).toRoutine (win 0)) scrubWindowIndicesRoutine

theorem scrubBeforeSplice_runs (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (cert : Certificate t J x) (legal : J.Legal) (input : Loaded x (windowBank s))
    (sp : Split s.heap k f) :
    ∃ y w, scrubBeforeSplice.Runs s y 54799 s.size ∧ Split y.heap w f ∧
      keep (windowBank s) (windowBank y) ∧ ExteriorIndices x tab s k w := by
  let u := s.put (win 4) .nil
  have save : keep (windowBank s) (windowBank u) := by
    intro j hj
    have ne : win j ≠ win 4 := fun e => by
      have : j.val = 4 := congrArg Fin.val e
      omega
    exact Function.update_of_ne ne ..
  have valid : Loaded x (windowBank u) := by
    constructor
    · intro j m;rw [save j (ports_safe j m)];exact input.sites j m
    intro j m
    have hi : 5 ≤ j.val := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> decide
    rw [save j hi]
    exact input.guards j m
  obtain ⟨dest,paths⟩ := all_paths live log valid rfl
  obtain ⟨y,w,run,part,out⟩ := scrubWindowIndicesRoutine_runs (s:=u) sp paths
  have init : ((FingerTree24Mut.Step.clear (win 4)).toRoutine (win 0)).Runs s u 1 s.size :=
    (FingerTree24Mut.Step.sound _ _ (show (FingerTree24Mut.Step.clear (win 4)).exec s = some u
      from rfl)).1
  have eq : sitePorts.map (windowBank u).reg = sitePorts.map (windowBank s).reg :=
    List.map_congr_left fun j m => save j (ports_safe j m)
  have sel (i) : selected u i ↔ selected s i := by rw [← port_selection,← port_selection,eq]
  have walk := traversed (s:=u) live log rfl paths
  refine ⟨y,w,(Routine.seq_runs (win 0) init run).mono le_rfl (max_le le_rfl le_rfl),part,
    fun j hj => (out.saved j (by omega)).trans (save j hj),?_⟩
  have idx := exterior_indices live log cert legal walk out
  have same : omitSite u = omitSite s := by
    funext q;cases q <;> simp [omitSite,sel]
  have ext (zs : List SiteData) : exterior s zs = exterior u zs := by simp [exterior,sel]
  refine ⟨idx.keys,idx.other,fun d v m => ?_,fun d c m => ?_⟩
  · simpa only [scrubIncident,omitHits,same,ext] using idx.incident d v m
  simpa only [scrubCut,omitHits,same,ext] using idx.shortcut d c m

end DCH.Unified.Merger.DisjointCoreWindow
