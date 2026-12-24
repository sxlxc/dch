module
public import DCH.Unified.Merger.DisjointCoreWindow.DamageSet
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

def directCuts (x : Data) (lo p hi : Loc) :=
  (wingCut x false lo).toFinset ∪ (linkedCut x p).toFinset ∪ (wingCut x true hi).toFinset

variable {x : Data} {r : ℕ} {h g : Heap} {tab : IncidentTable}
  {J : Inputs} {t : Params} {d : Bool} {lo p hi : Loc} {i : ℕ} {s : Store R_win 10}

theorem wing_strict {v : Loc} {c : Cut} (east : Bool) (hit : c ∈ linkedCut x v) :
    c ∈ wingCut x east v := by
  change linkedCut x v = some c at hit
  rw [wingCut,hit];rfl

theorem directCuts_strict (graph : Graph x r h) (dir : Direction t J x d)
    (lane : [lo,p,hi] ⊆ x.lane d) {c : Cut} (mc : c ∈ x.cuts d) {k : Shortcut}
    (ev : c.symbolic.evalOption t = some k)
    (strict : ∃ v ∈ [lo,p,hi], k.height (v.eval t).1 < (v.eval t).2) :
    c ∈ directCuts x lo p hi := by
  obtain ⟨v,m,lt⟩ := strict
  have hit := (linked_strict graph dir (lane m) mc ev).mpr lt
  simp only [directCuts,Finset.mem_union,Option.mem_toFinset]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact .inl (.inl (wing_strict false hit))
  · exact .inl (.inr hit)
  exact .inr (wing_strict true hit)

theorem originSites_iff {v : Loc} :
    i ∈ originSites x v true ∪ originSites x v false ↔
      ∃ z ∈ x.both, (OriginAt z true v ∨ OriginAt z false v) ∧ i = z.addr := by
  simp only [Finset.mem_union,originSites,List.mem_toFinset,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  grind

theorem ownerSites_iff :
    i ∈ (damageOwners x lo p hi).biUnion (ownerSites x) ↔
      ∃ z ∈ x.both, ∃ o ∈ z.owner, o ∈ damageOwners x lo p hi ∧ i = z.addr := by
  simp only [Finset.mem_biUnion,ownerSites,List.mem_toFinset,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Option.mem_def]
  grind

private theorem regroup (a b c d e f g h j : Prop) :
    (a ∨ (b ∨ e ∨ g) ∨ (c ∨ f ∨ h) ∨ d ∨ j) ↔
      ((a ∨ b ∨ c ∨ d) ∨ e ∨ f) ∨ g ∨ h ∨ j := by tauto

theorem relevant_iff (graph : Graph x r h) (lane : [lo,p,hi] ⊆ x.lane d) :
    relevant x lo p hi i ↔ i ∈ damageSites x d lo p hi (directCuts x lo p hi) := by
  have side (v : Loc) (m : v ∈ [lo,p,hi]) := lane_side graph (lane m)
  rw [damageSites,Finset.mem_union,localSites,Finset.mem_union,Finset.mem_union,ownerSites_iff]
  have split : (∃ c ∈ directCuts x lo p hi, i ∈ hitList (x.archive (!d)) c.edge) ↔
      (∃ c ∈ wingCut x false lo, i ∈ hitList (x.archive (!d)) c.edge) ∨
      (∃ c ∈ linkedCut x p, i ∈ hitList (x.archive (!d)) c.edge) ∨
      (∃ c ∈ wingCut x true hi, i ∈ hitList (x.archive (!d)) c.edge) := by
    simp only [directCuts,Finset.mem_union,Option.mem_toFinset]
    grind
  simp only [Finset.mem_biUnion,List.mem_toFinset,originSites_iff,split,List.mem_cons,
    List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,relevant,affected,
    wingAffected,Bool.true_eq_false,false_and,false_or,true_and,side lo (by simp),side p (by simp),side hi (by simp)]
  exact regroup ..

/-- The physical port bank enumerates precisely the three guard and pivot cut
indices, the two replaced segments, the origins and the damaged owners. -/
theorem port_cover (graph : Graph x r h) (lane : [lo,p,hi] ⊆ x.lane d)
    (sel : ∀ j, selected s j ↔ relevant x lo p hi j) :
    Word.ptr i ∈ ArchivePath.sitePorts.map (windowBank s).reg ↔
      i ∈ damageSites x d lo p hi (directCuts x lo p hi) := by
  rw [ArchivePath.port_selection,sel,relevant_iff graph lane]

end DCH.Unified.Merger.DisjointCoreWindow
