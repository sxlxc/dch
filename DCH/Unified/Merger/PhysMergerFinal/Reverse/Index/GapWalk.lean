module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.GapStart
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open TieBookWrapper (Heap)
open scoped Classical

theorem walkVisible_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot}
    (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ) (p : Setup x sd τ f c j back)
    (ends : Refine.Ends f j.line) :
    ∀ n {s : State} {cur : Loc} {pre suf : List Loc}, suf.length ≤ n →
      ColumnRay.order back (x.lane sd) = pre ++ cur :: suf → cur.shortcut = none →
      (if back then (cur.eval τ).1 ≤ c.origin.1 else c.origin.1 ≤ (cur.eval τ).1) →
      lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (cur.eval τ).1 < roof (UpperChain (discretize T H)) (cur.eval τ).1 →
      RayRegs s j → LoopRegs s cur → CertRefine.Seed.Contains f s.heap →
      ∃ (t : State) (vis : List Loc), vis.Sublist suf ∧
        (∀ w ∈ vis, w.shortcut = none ∧ (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧ (if back then (w.eval τ).1 < c.origin.1 else c.origin.1 < (w.eval τ).1)) ∧
        (walkClipped back).Runs s t ((stepFee back + 2) * (vis.length + 2) + 1) s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
        RayRegs t j ∧ ∃ a b rt, HitRegs t a b rt ∧ Scan.Contact τ (if back then c.left else c.right) a b j.line ∧
          (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧ RayHit x sd a b rt := walkClipped_runs surf sg p ends

end DCH.Unified.Merger.TwoPhaseEngine.Wing
