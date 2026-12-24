module
public import DCH.Unified.Merger.TwoPhaseEngine.WingPath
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
  {scan : StageSource r I J K G b flip p xs f}


open ColumnRay Set SpineCore
namespace Wing
local notation "OldLane" => List.toFinset (Inputs.side (painted τ I K) b)
local notation "NewLane" => List.toFinset (Inputs.side (painted τ J G) b)
local notation "Cuts" => Data.family scan.x τ b
variable {w : Loc} {east : Bool} {start : Point}

theorem old_vertex (a : Slab τ scan) {z : Point} (m : z ∈ ClippedChain OldLane Cuts)
    (outside : z.1 ≤ (scan.lo.eval τ).1 ∨ (scan.hi.eval τ).1 ≤ z.1) :
    z ∈ ClippedChain NewLane Cuts := by
  have sub := clippedRegion_mono a.fr.shrink Cuts
  exact ⟨(a.fr.edit.guard_fiber a.fr.left a.fr.right outside).mp m.1,
    fun _ u _ v => m.2 (sub u) (sub v)⟩

theorem old_budget (a : Slab τ scan)
    (bound : if east then (scan.hi.eval τ).1 ≤ start.1 else start.1 ≤ (scan.lo.eval τ).1)
    (range : (w.eval τ).1 ∈ Icc a.w.faces.p.point.1 a.w.faces.q.point.1) :
    Budget east OldLane Cuts start (w.eval τ).1 20 := by
  obtain ⟨west,east_⟩ := closed_wing_bounds a.fr
  intro ys ord points
  cases east
  · apply le_trans (west ys ord _) (by decide)
    intro z mz
    have r : z.1 ∈ Icc (w.eval τ).1 start.1 := (points z mz).2
    exact ⟨old_vertex a (points z mz).1 (.inl (r.2.trans bound)),range.1.trans r.1,r.2.trans bound⟩
  apply le_trans (east_ ys ord _) (by decide)
  intro z mz
  have r : z.1 ∈ Icc start.1 (w.eval τ).1 := (points z mz).2
  exact ⟨old_vertex a (points z mz).1 (.inr (le_trans bound r.1)),le_trans bound r.1,
    r.2.trans range.2⟩

theorem old_found (a : Slab τ scan) {loc : Point → Loc} {t : State} {h : Heap}
    (path : Path east OldLane Cuts τ h loc)
    (m : start ∈ ClippedChain OldLane Cuts)
    (bound : if east then (scan.hi.eval τ).1 ≤ start.1 else start.1 ≤ (scan.lo.eval τ).1)
    (before : Before east start (w.eval τ).1) (o : Found east OldLane Cuts τ loc w t) :
    ∃ l r, Adjacent (ClippedChain OldLane Cuts) l r ∧
      Adjacent (ClippedChain NewLane Cuts) l r ∧ Exact.Bracket τ ⟨[],loc l,loc r,[]⟩ (w.eval τ) ∧
      bankRegs t (if east then 13 else 12) = .ptr (loc l).cache ∧
      bankRegs t (if east then 12 else 13) = .ptr (loc r).cache := by
  obtain ⟨l,r,adj,br,ptr⟩ := o
  have lo := br.left
  have hi := br.right
  change ((loc l).eval τ).1 ≤ _ at lo
  change _ < ((loc r).eval τ).1 at hi
  rw [path.eval _ adj.1] at lo
  rw [path.eval _ adj.2.1] at hi
  refine ⟨l,r,adj,?_,br,ptr⟩
  have lt := adj.2.2.1
  cases east
  · have le : r.1 ≤ (scan.lo.eval τ).1 :=
      (adj.2.2.2 _ m (lo.trans_lt before)).trans bound
    refine ⟨old_vertex a adj.1 (.inl (lt.le.trans le)),old_vertex a adj.2.1 (.inl le),lt,?_⟩
    intro z mz lz
    by_contra! bad
    exact bad.not_ge (adj.2.2.2 _ ((a.fr.edit.outside_vertex Cuts
      (.inl ⟨_,a.fr.left,bad.trans_le le⟩)).mpr mz) lz)
  have le : (scan.hi.eval τ).1 ≤ l.1 := le_trans bound (le_of_not_gt fun bad =>
    hi.not_ge (le_trans (adj.2.2.2 _ m bad) before))
  refine ⟨old_vertex a adj.1 (.inr le),old_vertex a adj.2.1 (.inr (le.trans lt.le)),lt,?_⟩
  intro z mz lz
  exact adj.2.2.2 _ ((a.fr.edit.outside_vertex Cuts
    (.inr ⟨_,a.fr.right,le.trans_lt lz⟩)).mpr mz) lz

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
