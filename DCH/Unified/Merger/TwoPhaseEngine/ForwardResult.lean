module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical


/-- A classified inversion is still on the worklist, with both child
headers, their open trees and the bracket available to the contact scan. -/
inductive RoundResult (x : Data) (sd : Bool) (τ : Params) (base : Heap)
    (s : State) (j : Job S T H) (js : List (Job S T H)) (done : List SiteData)
    (w : Word) (g : Heap) (n : ℕ) (q : PayloadQuery j.state j.a j.d)
    (W : EdgeWindows S (discretize T H)) (loc : Point → Loc) (start : Point) :
    Twin → ℕ → ℕ → Prop
  | paused {a z scratch} (stop : PayloadPause q)
      (park : Parked x sd τ (Phase.ready s w) a j w z stop)
      (layout : Layout base a js (z::done))
      (cert : CellTrace W j.a j.d j.state [.normal j.a j.d stop.saved] []) :
      RoundResult x sd τ base s j js done w g n q W loc start
        (Banks.store a.reg scratch a.heap) (reserve js (z::done)) 68
  | selected {a i c z y scratch} (free : q.colors.Uncolored (i+1)) (fit : Fits j c i free.real.2)
      (layout : Layout base a
        (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done)
      (fixed : Fixed s a)
      (hi : y.hi.matches τ true (.selected c)) (lo : z.lo.matches τ false (.selected c))
      (drop : 1 + probeBudget S j.a.point.1 c.origin.1 +
        probeBudget S c.origin.1 j.d.point.1 ≤ j.budget) :
      RoundResult x sd τ base s j js done w g n q W loc start
        (Banks.store a.reg scratch a.heap)
        (reserve (eastJob j c i free.real.2 z :: westJob j c i free.real.2 y :: js) done)
        (87 + classifyFee T H start c.origin + normalCost c)
  | inverted {t y i l r} {e f : EdgeEquality S T H} (free : q.colors.Uncolored (i+1))
      (fork : Fork s t j w g n i l r)
      (hit : Discovered W j.a.point.1 (j.state.rows.get i free.real.2).p.1 j.d.point.1 e f)
      (hp : y.heap = flagged l r t.heap) (ports : Loaded y l r)
      (bracket : ∃ u ∈ j.z.inner, u.eval τ = (j.state.rows.get i free.real.2).p ∧
        Wing.Found true T ∅ τ loc u y ∧ bankRegs y 6 = .ptr u.cache)
      (drop : 1 + probeBudget S j.a.point.1 e.point.1 +
        probeBudget S f.point.1 j.d.point.1 ≤ j.budget) :
      RoundResult x sd τ base s j js done w g n q W loc start (twin t y)
        (archiveReserve [l.site,r.site] + reserve js done)
        (96 + classifyFee T H start (j.state.rows.get i free.real.2).p)

variable {S T : Finset Point} {H : Finset Shortcut} {j : Job S T H}
  {js : List (Job S T H)} {done : List SiteData}

theorem trace_frame {sites : List SiteData} {k after_ : ℕ}
    (bill : TreeBill.Trace (siteReserve j.z) (archiveReserve sites) [(k,opFee)])
    (eq : after_ = archiveReserve sites + reserve js done) :
    TreeBill.Trace (reserve (j::js) done) after_ [(k,opFee)] := by
  have b : TreeBill (siteReserve j.z) (archiveReserve sites) k opFee := by
    simpa using bill.sum
  rw [eq]
  refine .cons ?_ (.nil _)
  simpa only [reserve,archiveReserve,List.map_cons,List.sum_cons,Nat.add_assoc] using
    b.frame (reserve js done)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
