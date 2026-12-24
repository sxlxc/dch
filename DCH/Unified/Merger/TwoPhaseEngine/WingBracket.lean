module
public import DCH.Unified.Merger.TwoPhaseEngine.WingWalk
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

open ColumnRay Wing Set

def wingBracketRoutine (east : Bool) : Machine := Wing.walk east 20

/-- Search towards the guard from a clipped vertex on the same wing.
Registers 12 and 13 in the saved bank return the landing and departure
cache pointers respectively. The frame includes any live patch tree. -/
theorem wingBracket_runs (a : Slab τ scan) {east : Bool} {loc : Point → Loc}
    {t : State} {h : Heap} {w : Loc} {start : Point}
    (path : Wing.Path east ((painted τ J G).side b).toFinset (scan.x.family τ b) τ h loc)
    (sub : CertRefine.Seed.Contains h t.heap) (cur : At t w (loc start))
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ ClippedChain ((painted τ J G).side b).toFinset (scan.x.family τ b),
      Exact.XSign true (Exact.point w) τ (loc z))
    (m : start ∈ ClippedChain ((painted τ J G).side b).toFinset (scan.x.family τ b))
    (bound : if east then (scan.hi.eval τ).1 ≤ start.1 else start.1 ≤ (scan.lo.eval τ).1)
    (before : Wing.Before east start (w.eval τ).1)
    (range : (w.eval τ).1 ∈ Icc a.w.faces.p.point.1 a.w.faces.q.point.1) :
    ∃ y, (wingBracketRoutine east).Runs t y (Wing.rate*20) t.size ∧
      Hardware.Audited (wingBracketRoutine east) t y (Wing.rate*20) t.size ∧
      Wing.Keep t y ∧ Found east ((painted τ J G).side b).toFinset
        (scan.x.family τ b) τ loc w y := by
  obtain ⟨west,east_⟩ := closed_wing_bounds a.fr
  have bud : Budget east ((painted τ J G).side b).toFinset (scan.x.family τ b)
      start (w.eval τ).1 20 := by
    intro ys ord points
    cases east
    · exact (west ys ord (fun z mz =>
        let r : z.1 ∈ Icc (w.eval τ).1 start.1 := (points z mz).2
        ⟨(points z mz).1,range.1.trans r.1,r.2.trans bound⟩)).trans (by decide)
    exact (east_ ys ord (fun z mz =>
      let r : z.1 ∈ Icc start.1 (w.eval τ).1 := (points z mz).2
      ⟨(points z mz).1,le_trans bound r.1,r.2.trans range.2⟩)).trans (by decide)
  obtain ⟨y,go,out⟩ := Wing.walk_runs path ready signs (a.fr.domain _ range).2 sub cur m before bud
  exact ⟨_,go,Hardware.audited go,out⟩

variable {scan : ReachableScan D r I J K G u b flip p xs f s}

/-- Normalized cut decks reserve both endpoint slots as null. Adding
an overlay invariant to that very heap would exclude all surviving cuts. -/
theorem UnifiedInput.normalized_cuts (e : UnifiedInput τ scan)
    {h : Heap} (sub : CertRefine.Seed.Contains e.frame h) (d : Bool)
    (ends : ∀ c ∈ scan.data.cuts d, ∃ row i, h.lookup c.addr = some row ∧ row 8 = .ptr i) :
    scan.data.cuts d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mc
  obtain ⟨_,_,lk⟩ := (e.outside.cuts d).payload c mc
  obtain ⟨row,i,rd,left⟩ := ends c mc
  obtain rfl := Option.some.inj (rd.symm.trans (sub _ _ lk))
  cases left

theorem UnifiedInput.endpoints_iff (e : UnifiedInput τ scan) :
    SpineCore.CutEndpoints scan.data e.state.heap ↔ ∀ d, scan.data.cuts d = [] := by
  constructor
  · intro ends d
    apply e.normalized_cuts (included e.split.eq e.split.sep) d
    intro c mc
    obtain ⟨_,_,_,row,rd,eq,_⟩ := ends d c mc
    exact ⟨_,_,rd,eq⟩
  intro empty d c mc
  rw [empty] at mc
  contradiction

end DCH.Unified.Merger.TwoPhaseEngine
