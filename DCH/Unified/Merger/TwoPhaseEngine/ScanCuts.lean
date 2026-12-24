module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactTrimRun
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

open Contact
variable {a b : State} {e f : EdgeEquality S T H} {q : PayloadQuery j.state j.a j.d}
  {W : EdgeWindows S (discretize T H)}

def Cuts (l r : ColumnRay.Shot) (a b : State) (τ : Params)
    (j : Job S T H) (i : ℕ) (hi : i < j.state.rows.size) (e f : EdgeEquality S T H) :=
  Aligned l.site true a τ (trimSlice .high e.point.1 (j.state.rows.left (i+1) hi)).1 ∧
  Aligned r.site false b τ (trimSlice .low f.point.1 (j.state.rows.right (i+1) hi)).1

theorem Fork.cuts (fork : Fork s t j w g n i l r) (src : Source x sd τ s j w g n)
    (lane : LaneAccess x sd h τ S) (sub : j.z.inner ⊆ x.lane sd)
    (len : j.z.keys.length = j.z.inner.length) (free : q.colors.Uncolored (i+1))
    (hit : Discovered W j.a.point.1 (j.state.rows.get i free.real.2).p.1 j.d.point.1 e f)
    (west : Contact.Found x sd h τ false e a) (east : Contact.Found x sd h τ true f b) :
    Cuts l r a b τ j i free.real.2 e f := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,_,_,_,_,_,lr,rr,lp,rp⟩ := br.geometry free src.rows src.points
  obtain ⟨_,left⟩ := west
  obtain ⟨_,right⟩ := east
  have v := (j.state.rows.get i free.real.2).ray.vertex
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  refine ⟨left.west_cut lane lr lp (fun _ m => sub (List.mem_of_mem_take m)) ?_ v hit.left,
    right.east_cut lane rr rp (fun _ m => sub (List.mem_of_mem_drop m)) ?_ v hit.right⟩
  · change (j.z.keys.take (i+1)).length = (j.z.inner.take (i+1)).length
    simp [len]
  change (j.z.keys.drop i).length = (j.z.inner.drop i).length
  simp [len]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
