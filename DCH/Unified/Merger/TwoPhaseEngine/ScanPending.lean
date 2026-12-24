module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanStrict
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)
open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}


open OracleArray
variable {a b u : State} {p d : ColumnRay.Shot} {e f : EdgeEquality S T H}
    {z z' : Crossing.Contact}

theorem Pending.trim (ready : Pending x sd τ j)
    (fork : Fork s t j w g n i l r) (free : q.colors.Uncolored (i+1))
    (hit : Discovered W j.a.point.1 (j.state.rows.get i free.real.2).p.1 j.d.point.1 e f)
    (cut : Deleted (stashHead (reload t b)) a b u l r p d τ
      (trimSlice .high e.point.1 (j.state.rows.left (i+1) free.real.2)).1
      (trimSlice .low f.point.1 (j.state.rows.right (i+1) free.real.2)).1)
    (west : Patched y.heap p true z τ e) (east : Patched y.heap d false z' τ f)
    (lo : j.a.Ordered (.equality e)) (hi : (SiteEnd.equality f).Ordered j.d) :
    Pending x sd τ (cutWest j e i free.real.2 (z.finish p.site true)) ∧
    Pending x sd τ (cutEast j f i free.real.2 (z'.finish d.site false)) := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,_,_,_,_,_,lr,rr,_⟩ := br.geometry free ready.rows ready.points
  obtain ⟨_,_,_,lt,rt⟩ := cut.both
  obtain ⟨_,_,left⟩ := lt.trimmed
  obtain ⟨_,_,right⟩ := rt.trimmed
  have ls := left.sublist.trans (show l.site.inner.Sublist j.z.inner by rw [br.xl];apply List.take_sublist)
  have rs := right.sublist.trans (show r.site.inner.Sublist j.z.inner by rw [br.xr];apply List.drop_sublist)
  have lk := left.canonical (by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
    change j.z.keys.take (i+1) = Candidate.keys (j.z.inner.take (i+1))
    rw [ready.keys,Candidate.keys,Candidate.keys,List.map_take])
  have rk := right.canonical (by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
    change j.z.keys.drop i = Candidate.keys (j.z.inner.drop i)
    rw [ready.keys,Candidate.keys,Candidate.keys,List.map_drop])
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  exact ⟨⟨lo,lr.trimHigh _ hit.left.2.le,rfl,ready.low,west.valid,left.retained,lk,rfl,ready.side,
    ls.trans ready.lane,fun _ m => ready.neighbors _ (ls.subset m)⟩,
    ⟨hi,rr.trimLow _ hit.right.1.le,rfl,east.valid,ready.high,right.retained,rk,rfl,ready.side,
    rs.trans ready.lane,fun _ m => ready.neighbors _ (rs.subset m)⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
