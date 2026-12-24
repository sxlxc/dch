module
public import DCH.Unified.Merger.DisjointCoreWindow.ExteriorHits
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

variable {s : Store R_win 10} {x : Data} {r : ℕ} {d : Bool} {v : Loc} {c : Cut}
    {h w g k f : Heap} {base tab : IncidentTable} {dead : Finset ℕ}

theorem exterior_origin (live : LiveGraph x r h g base)
    (log : ReleaseLog x g base ∅ k tab dead) (mv : v ∈ x.all) (high : Bool) (i : ℕ) :
    Origins.get (scrubIncident s (tab v)) high = some i ↔
      ∃ z ∈ exterior s x.both, OriginAt z high v ∧ i = z.addr := by
  obtain ⟨_,l,r',_⟩ := log.static v
  have eq : Origins.get (scrubIncident s (tab v)) high =
      omitSite s (Origins.get (base v) high) := by
    cases high <;> simp [Origins.get,scrubIncident,l,r']
  rw [eq,omitted_iff,live.origins v mv high i]
  constructor
  · rintro ⟨⟨z,m,o,rfl⟩,keep⟩
    exact ⟨z,List.mem_filter.mpr ⟨m,decide_eq_true keep⟩,o,rfl⟩
  rintro ⟨z,m,o,rfl⟩
  obtain ⟨m,keep⟩ := List.mem_filter.mp m
  exact ⟨⟨z,m,o,rfl⟩,of_decide_eq_true keep⟩

theorem scrubIncident_runs (live : LiveGraph x r h g base)
    (log : ReleaseLog x g base ∅ k tab dead) (mv : v ∈ x.lane d)
    (sp : Split s.heap w f) (read : w.lookup (tab v).addr = some (incidentRow (tab v)))
    (cur : (windowBank s).reg 2 = .ptr (tab v).addr) :
    ∃ t y u, (scrubRowRoutine false).Runs s t 252 s.size ∧
      Split t.heap y f ∧ y.keys = w.keys ∧ u = scrubIncident s (tab v) ∧
      y.lookup (tab v).addr = some (incidentRow u) ∧
      (∀ j, j ≠ (tab v).addr → y.lookup j = w.lookup j) ∧
      (∀ i, selected t i ↔ selected s i) ∧
      (∀ high i, Origins.get u high = some i ↔
        ∃ z ∈ exterior s x.both, OriginAt z high v ∧ i = z.addr) ∧
      u.hitSites.read.Perm (hitList (exterior s (x.archive (!d))) (x.segment d v)) := by
  obtain ⟨t,y,run,out,lk,same,sel,_,keys⟩ := scrubRowRoutine_runs false sp cur read
  rw [cleaned_incident] at lk
  refine ⟨t,y,_,run,out,keys,rfl,lk,same,sel,exterior_origin live log (inAll mv),?_⟩
  apply omitHits_exact
  rw [(log.static v).2.2.2]
  exact live.hits.segment d v mv

theorem scrubCut_runs (live : LiveGraph x r h g base) (mc : c ∈ x.cuts d)
    (sp : Split s.heap w f) (before tail : Word) (read : w.lookup c.addr = some (cutRow c before tail))
    (cur : (windowBank s).reg 2 = .ptr c.addr) :
    ∃ t y, (scrubRowRoutine true).Runs s t 168 s.size ∧
      Split t.heap y f ∧ y.keys = w.keys ∧
      y.lookup c.addr = some (cutRow (scrubCut s c) before tail) ∧
      (∀ j, j ≠ c.addr → y.lookup j = w.lookup j) ∧
      (∀ i, selected t i ↔ selected s i) ∧
      (scrubCut s c).hitSites.read.Perm (hitList (exterior s (x.archive (!d))) c.edge) := by
  obtain ⟨t,y,run,out,lk,same,sel,_,keys⟩ := scrubRowRoutine_runs true sp cur read
  rw [cleaned_cut] at lk
  exact ⟨t,y,run,out,keys,lk,same,sel,omitHits_exact s (live.hits.shortcut d c mc)⟩

end DCH.Unified.Merger.DisjointCoreWindow
