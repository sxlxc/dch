module
public import DCH.Unified.Merger.TwoPhaseEngine.StampPayload
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront
open DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp PhysMergerStep Historical Overlay Filter SideQueue Opening
open SplitterFast (fastSplitter)
open scoped Classical

namespace Stamp

variable {S V T U : Finset Point} {H L K : Finset Shortcut}
  {a d : SiteEnd S V H} {rows : List (SiteInput S)} {τ : Params}
  {z : SiteData} {old c : ProtectedColoring z.entries.length} {red blue : Option Point}

/-- Shrinking the permitted search interval changes neither the heap nor
the potential. This works for both physical splitter layouts. -/
theorem closed_shrink
    (tree : fastSplitter.closed z.handle z.entries old z.splitterPhi z.storage)
    (smaller : old.Shrinks c) :
    fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage := by
  change SplitterFast.closed _ _ _ _ _ at tree ⊢
  rcases tree with vacant|⟨ne,j,v,g,header,rep⟩
  · exact .inl vacant
  refine .inr ⟨ne,j,v,g,header,?_⟩
  cases j
  · obtain ⟨xs,p,m,eq,shape,left,right,⟨l,r,loc⟩,phi⟩ :=
      (show SplitterFast.Single _ _ _ _ _ from rep)
    exact ⟨xs,p,m,eq,shape,left,right,⟨l,r,loc.shrink smaller⟩,phi⟩
  obtain ⟨xs,ys,zs,p,q,f,h,layout,eq,sorted,valid,phi⟩ :=
    (show SplitterFast.JoinedRep _ _ _ _ _ from rep)
  exact ⟨xs,ys,zs,p,q,f,h,layout,eq,sorted,valid.shrinks smaller,phi⟩

/-- Two tests suffice. The first row beyond the red prefix must not be
red. The last row before the blue suffix must not be blue. Either test
is vacuous when its guard is at the sentinel. -/
def GuardTests (rows : List (SiteInput S)) (red blue : Option Point)
    {n : ℕ} (old : ProtectedColoring n) :=
  (∀ i (hi : i < rows.length), i = old.redEnd.val → ¬ siteRed red rows[i]) ∧
  (∀ i (hi : i < rows.length), i+1 = old.beforeBlue.val → ¬ siteBlue blue rows[i])

theorem guards_iff (bits : ExactColors (z:=z) rows red blue c) :
    GuardTests rows red blue old ↔ old.Shrinks c := by
  have len := bits.1
  have tests (i) (hi : i < rows.length) := bits.2 i hi
  simp only [ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_decide] at tests
  constructor
  · rintro ⟨left,right⟩
    constructor
    · by_contra! bad
      have pos : old.redEnd.val < rows.length := by have := c.redEnd.isLt; omega
      exact left _ pos rfl ((tests _ pos).1.mp bad)
    by_contra! bad
    have pos : old.beforeBlue.val - 1 < rows.length := by have := old.beforeBlue.isLt; omega
    exact right _ pos (by omega) ((tests _ pos).2.mp (by omega))
  rintro ⟨left,right⟩
  exact ⟨fun i hi eq hit => by have := (tests i hi).1.mpr hit;omega,
    fun i hi eq hit => by have := (tests i hi).2.mpr hit;omega⟩

/-- A local invariant for a stored splitter. Only the two guard
positions need to agree with the two old facing exits. -/
def Guards (τ : Params) (S V : Finset Point) (H : Finset Shortcut) (z : SiteData) :=
  Opening.Retained z → ∃ old,
    fastSplitter.closed z.handle z.entries old z.splitterPhi z.storage ∧
    ∀ a d : SiteEnd S V H, z.lo.matches τ false a → z.hi.matches τ true d →
    ∀ rows : List (SiteInput S), rows.map SiteInput.p = z.inner.map (Loc.eval τ) →
    GuardTests rows a.redExit d.blueExit old

theorem Guards.fresh
    (tree : fastSplitter.closed z.handle z.entries (CertRefine.SplitterIO.allBoth _)
      z.splitterPhi z.storage) (len : z.keys.length = z.inner.length) :
    Guards τ S V H z := by
  refine fun _ => ⟨_,tree,?_⟩
  intro a d _ _ rows pts
  have n := congrArg List.length pts
  simp only [List.length_map] at n
  have eq : rows.length = z.entries.length := by simp [SiteData.entries,len,n]
  constructor
  · intro i hi same
    change i = z.entries.length at same
    omega
  intro i _ same
  change i+1 = 0 at same
  omega

theorem Guards.recover (guards : Guards τ S V H z) (len : z.keys.length = z.inner.length)
    (lo : z.lo.matches τ false a) (hi : z.hi.matches τ true d)
    (pts : rows.map SiteInput.p = z.inner.map (Loc.eval τ))
    (ordered : rows.Pairwise (fun u v => u.p.1 < v.p.1))
    (joined : Opening.Retained z) :
    ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage ∧
      ExactColors (z:=z) rows a.redExit d.blueExit c := by
  obtain ⟨old,tree,test⟩ := guards joined
  have n := congrArg List.length pts
  simp only [List.length_map] at n
  have eq : rows.length = z.entries.length := by simp [SiteData.entries,len,n]
  obtain ⟨c,bits⟩ := site_coloring rows ordered a.redExit d.blueExit
  have accurate : ExactColors (z:=z) rows a.redExit d.blueExit (eq ▸ c) :=
    ⟨eq,fun i h => by rw [inspect_cast,bits i h]⟩
  exact ⟨_,closed_shrink tree ((guards_iff accurate).mp (test _ _ lo hi _ pts)),accurate⟩

theorem joinedColors {tab : CandidateTable S} {view : SpliceView}
    {rs : List (Bool × SiteData)} (sites : Sites tab a d)
    (al : sites.bands.Forall₂ (HistoricalRow τ view L) rs)
    (known : ∀ z ∈ stream false rs, z.keys.length = z.inner.length ∧ Guards τ S V H z) :
    JoinedColors sites ((rs.map Prod.snd).map reset) := by
  induction sites generalizing rs with
  | done => cases al;rfl
  | step cell tail ih =>
    cases al with
    | @cons _ dz _ rest head more =>
      obtain ⟨d,z⟩ := dz
      cases cell with
      | forward a d arc =>
        cases d
        · obtain ⟨len,guards⟩ := known z List.mem_cons_self
          refine ⟨guards.recover len head.1 head.2.1 (arc.valid.1.points.trans head.2.2.symm)
            arc.valid.1.ordered,ih more (fun w m => known w (.tail _ m))⟩
        contradiction
      | reverse =>
        cases d
        · contradiction
        exact ih more known

end Stamp

end DCH.Unified.Merger.TwoPhaseEngine
