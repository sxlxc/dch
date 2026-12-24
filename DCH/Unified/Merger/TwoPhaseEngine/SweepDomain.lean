module
public import DCH.Unified.Merger.TwoPhaseEngine.Witness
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

open ColumnRay

/-- The domain needed when each comparison consumes the left child and
the next comparison is made on the right child alone. -/
inductive RightSweep (τ : Params) : List Loc → List ℝ → Prop
  | done (vs) : RightSweep τ vs []
  | step (v : ColumnRay.Window) (z : Point) {rest}
      (bracket : Exact.Bracket τ v z) (tail : RightSweep τ v.right rest) :
      RightSweep τ v.all (z.1 :: rest)

theorem RightSweep.capacity {vs : List Loc} {cuts : List ℝ}
    (sweep : RightSweep τ vs cuts) (pos : vs ≠ []) : cuts.length + 1 ≤ vs.length := by
  induction sweep with
  | done => exact List.length_pos_iff.mpr pos
  | step v z _ _ ih =>
    have h := ih (by simp [ColumnRay.Window.right])
    simp only [ColumnRay.Window.all,ColumnRay.Window.left,List.length_append,
      List.length_cons,List.length_nil]
    omega

private theorem multiple {S V : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable S}
    {i j : SiteEnd S V H} (sites : Sites tab i j) {view : SpliceView}
    (left : i.point.1 < view.old.1) (right : view.old.1 < j.point.1)
    (old : view.old ∈ upperVertices V) {rows : List (Bool × SiteData)}
    (al : List.Forall₂ (HistoricalRow τ view L) sites.bands rows)
    (rev : 0 < History.reverseCount sites.bands) : 2 ≤ sites.cuts.length := by
  cases sites with
  | done => exact (left.asymm right).elim
  | step cell tail =>
    cases tail with
    | step => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    | done =>
      cases cell with
      | forward => exact (Nat.lt_irrefl _ rev).elim
      | reverse =>
        cases al with
        | @cons _ row _ _ head =>
          rcases row with ⟨_|_,z⟩
          · contradiction
          obtain ⟨e,f,west,east,span,_⟩ := head
          apply (span.empty _ old _).elim
          rw [west,east]
          exact ⟨left.le,right.le⟩

theorem singleton_sweep_domain (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s, ∀ᶠ τ in levels,
      Nonempty (Slab τ (ofScan scan)) ∧ ∀ a : Slab τ (ofScan scan),
        2 ≤ a.w.faces.part.live.cuts.length ∧
        ¬ RightSweep τ scan.patch.rows a.w.faces.part.live.cuts := by
  obtain ⟨D,r,u,f,s,scan,ready,_⟩ := reachable_padding p
  refine ⟨D,r,u,f,s,scan,?_⟩
  filter_upwards [ready,padding_alternates (single_delete p) (tail:=[]) rfl] with τ exists_ alt
  refine ⟨exists_,fun a => ?_⟩
  obtain ⟨g,z,edge,gate,top,mem,arc⟩ := alt.witness
  have rev := (forced (A:=painted τ (single p) ∅) a.fr rfl rfl a.old edge gate top mem arc).1
  have many := multiple a.w.faces.part.live a.w.faces.left a.w.faces.right
    a.fr.edit.old_vertex a.aligned rev
  refine ⟨many,fun pass => ?_⟩
  have bound := pass.capacity (by simp [PatchRows.rows])
  rw [scan.patch.length,List.length_nil] at bound
  omega

end DCH.Unified.Merger.TwoPhaseEngine
