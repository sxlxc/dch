module
public import DCH.Unified.Merger.TwoPhaseEngine.EqualityProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

open Fusion OracleArray
variable {lane : List Loc} {tab : CandidateTable T} {block : HeldSegment S H tab}
  {rows : Slice (SiteInput T)} {ls rs : List TaggedPoint}

/-- On the first query both exits are absent. Every genuine row
is eligible, so precisely the empty slice can pause. -/
theorem equality_free (q : PayloadQuery (.fresh rows) (.equality block.a) (.equality block.b))
    (i : ℕ) (hi : i < rows.size) : q.colors.Uncolored (i+1) := by
  have check := q.bits i hi
  simp only [SiteInput.test_eq] at check
  simp [ProtectedColoring.inspect,SiteEnd.redExit,SiteEnd.blueExit,siteRed,siteBlue] at check
  unfold ProtectedColoring.Uncolored
  omega

theorem candidate_step_runs (x : Data) (frame : Access.Frame s' lane z prev next lowWord highWord w g)
    (pos : (low s').reg 0 = .ptr z.addr)
    (model : CandidateModels (!b) τ block z) (tree : ReverseTree (!b) h z)
    (span : SliceRows block.a.point block.b.point rows)
    (cur : Direct.Cursors (g.erase z.addr) lowWord highWord ls rs)
    (inner : ∀ v ∈ z.inner, ∃ i j, ShadowNeighbors lane v (some i) (some j))
    (nd : z.ids.Nodup)
    (lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → g.lookup l.addr = some (lineRow l)) :
    let cap := s'.size+6+fastSplitter.C*(1+z.entries.length)
    ∃ t k sites, (probeBranch true).Runs s' t k cap ∧
      Hardware.Audited (probeBranch true) s' t k cap ∧
      k + archiveReserve sites ≤ siteReserve z + probeFee + 129 ∧
      ((rows.size = 0 ∧ ∃ y, sites = [y] ∧ Clean t.heap y ∧ Oriented x b [y] ∧ y.polarity = b ∧
        y.lo.matches τ false (.equality block.a) ∧ y.hi.matches τ true (.equality block.b) ∧
        y.inner = [] ∧ (low t).reg 0 = w) ∨
      (∃ i, ∃ l r : ColumnRay.Shot, sites = [l.site,r.site] ∧ saved t = saved s' ∧
        Branch z s' t g (i+1) l r ∧ l.site.polarity = b ∧ r.site.polarity = b ∧
        ∃ hi : i < rows.size, let p := (rows.get i hi).p
          p.1 ∈ Set.Ioo block.a.point.1 block.b.point.1 ∧
          SliceRows block.a.point p (rows.left (i+1) hi) ∧
          SliceRows p block.b.point (rows.right (i+1) hi) ∧
          l.site.inner.map (Loc.eval τ) = (rows.left (i+1) hi).items.map SiteInput.p ∧
          r.site.inner.map (Loc.eval τ) = (rows.right (i+1) hi).items.map SiteInput.p)) := by
  intro cap
  have pts := model.2.2.1.trans span.points.symm
  have pol : z.polarity = b := by simpa using model.2.2.2.2.1
  let q : PayloadQuery (.fresh rows) (.equality block.a) (.equality block.b) :=
    PayloadQuery.fresh span
  obtain ⟨t,k,sites,run,audit,bill,out⟩ := step_runs frame pos q (equality_bits (block:=block) tree pts)
    (fresh_shrinks tree.tree _) (equality_oracle model frame.reads inner) tree.plain cur inner nd lines
    model.1 model.2.1 pts (equality_oriented (x:=x) model)
  rw [tree.closed] at run audit
  refine ⟨_,_,_,run,audit,bill,?_⟩
  rcases out with ⟨stop,y,rfl,_,tail,clean,lo,hi,dir,same,side,_⟩|⟨i,l,r,rfl,bank,free,kids,_⟩
  · have zero : rows.size = 0 := by
      by_contra! ne
      exact stop.covered 1 (equality_free q 0 (by omega))
    refine .inl ⟨zero,y,rfl,clean,dir,side.trans pol,lo,hi,?_,tail⟩
    have len := congrArg List.length same
    change (y.inner.map (Loc.eval τ)).length = (rows.items.map SiteInput.p).length at len
    simpa [zero] using len
  obtain ⟨hi,_,_,_,loc,_,le,ri,lpts,rpts⟩ := kids.geometry free span pts
  exact .inr ⟨i,l,r,rfl,bank,kids,kids.sideL.trans pol,kids.sideR.trans pol,
    hi,loc,le,ri,lpts,rpts⟩


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
