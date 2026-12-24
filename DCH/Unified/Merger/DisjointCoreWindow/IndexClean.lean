module
public import DCH.Unified.Merger.DisjointCoreWindow.IndexCoverage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Scrubbing

variable {x : Data} {r : ℕ} {h g k w : Heap} {a tab : IncidentTable} {dead : Finset ℕ}
  {s y : Store R_win 10} {dest : Targets} {v : Loc} {c : Cut} {d : Bool}
  {t : Params} {J : Inputs}

theorem omit_same {q : Option ℕ} (off : ∀ i, q = some i → ¬ selected s i) :
    omitSite s q = q := by
  cases q with
  | none => rfl
  | some i => simp [omitSite,off i rfl]

theorem hits_same {hits : HitSites} (off : ∀ i ∈ hits.read, ¬ selected s i) :
    omitHits s hits = hits := by
  funext j
  apply omit_same
  intro i e
  exact off i (List.mem_filterMap.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,e⟩)

theorem segment_read (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (mv : v ∈ x.lane d) :
    (tab v).hitSites.read.Perm (hitList (x.archive (!d)) (x.segment d v)) := by
  rw [(log.static v).2.2.2]
  exact live.hits.segment _ _ mv

theorem clean_incident (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (walk : Traversed x tab s dest) (out : Scrubbed s y k w (tag x tab) dest)
    (mv : v ∈ x.lane d) :
    w.lookup (tab v).addr = some (incidentRow (scrubIncident s (tab v))) := by
  have rd := ((log.state live).paths _ (inAll mv)).record
  rw [out.read _ _ rd]
  split
  · rw [edited,tag_incident live log (inAll mv)]
    exact congrArg some (cleaned_incident s _)
  next off =>
    have origin (high : Bool) :
        omitSite s (Origins.get (tab v) high) = Origins.get (tab v) high := by
      apply omit_same
      intro i e sel
      have orig : Origins.get (a v) high = some i := by
        simpa [Origins.get,(log.static v).2.1,(log.static v).2.2.1] using e
      obtain ⟨z,m,at_,rfl⟩ := (live.origins _ (inAll mv) high i).mp orig
      exact off (walk.origin m sel at_)
    have hit : omitHits s (tab v).hitSites = (tab v).hitSites := by
      apply hits_same
      exact fun i m sel => off (walk.segment ((segment_read live log mv).mem_iff.mp m) sel)
    have l : omitSite s (tab v).originLeftSite = _ := origin true
    have r : omitSite s (tab v).originRightSite = _ := origin false
    simp only [scrubIncident,hit,l,r]
    rfl

theorem clean_cut (live : LiveGraph x r h g a)
    (walk : Traversed x tab s dest) (out : Scrubbed s y k w (tag x tab) dest)
    (dir : Direction t J x d) (legal : J.Legal) (mc : c ∈ x.cuts d)
    {before tail : Word} (rd : k.lookup c.addr = some (cutRow c before tail)) :
    w.lookup c.addr = some (cutRow (scrubCut s c) before tail) := by
  rw [out.read _ _ rd]
  split
  · have eq : tag x tab c.addr = some true := by simp [tag,inCuts mc]
    rw [edited,eq]
    exact congrArg some (cleaned_cut s _ _ _)
  next off =>
    have hit : omitHits s c.hitSites = c.hitSites := by
      apply hits_same
      exact fun i m sel => off (walk.shortcut live.graph dir legal mc
        ((live.hits.shortcut _ _ mc).mem_iff.mp m) sel)
    rw [scrubCut,hit]

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow
