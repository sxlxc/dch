module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardNormal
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

open FingerTree24Mut (Step)

/-- Recover the two stop pointers, both partial lines and the common
locator from the marked child descriptors. The bracket bank stays intact. -/
def loadFaces : Step R_tp 10 := .seqList [
  .read (port 2) 4 (port 5), .read (port 2) 3 (port 6), .read (port 3) 3 (port 7),
  .read (port 2) 2 (port 8), .read (port 3) 2 (port 9)]

def Loaded (z : State) (l r : ColumnRay.Shot) :=
  FacingPorts z l r ∧ z.reg (port 5) = .ptr (l.bound true).vertex.addr ∧
  z.reg (port 6) = l.stop ∧ z.reg (port 7) = r.stop ∧
  z.reg (port 8) = optPtr ((l.bound true).line.map Line.addr) ∧
  z.reg (port 9) = optPtr ((r.bound false).line.map Line.addr)

theorem Fork.loadFaces_runs (fork : Fork s t j w g n i l r)
    (ports : FacingPorts y l r) (heap : y.heap = flagged l r t.heap) :
    ∃ z, (loadFaces.toRoutine (port 27)).Runs y z 9 y.size ∧
      Loaded z l r ∧ z.heap = y.heap ∧ bankRegs z = bankRegs y := by
  obtain ⟨_,_,_,br,_⟩ := fork
  have ne : (l.bound true).addr ≠ (r.bound false).addr := by
    intro eq
    exact br.separate (a:=(l.bound true).addr) (by simp [Shot.cells]) (by simp [Shot.cells,eq])
  have low : y.heap.lookup (l.bound true).addr = some (invertRow (l.bound true) l.stop) := by
    rw [heap,flagged,Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert]
  have high : y.heap.lookup (r.bound false).addr = some (invertRow (r.bound false) r.stop) := by
    rw [heap,flagged,Finmap.lookup_insert]
  let z := ((((y.put (port 5) (.ptr (l.bound true).vertex.addr)).put (port 6) l.stop).put
    (port 7) r.stop).put (port 8) (optPtr ((l.bound true).line.map Line.addr))).put
    (port 9) (optPtr ((r.bound false).line.map Line.addr))
  have ev : loadFaces.exec y = some z := by
    simp (disch := apply Fusion.ports;decide) [loadFaces,Step.seqList,Step.exec,z,Store.put,
      ports.1,ports.2,low,high]
    rfl
  refine ⟨z,(Step.sound _ _ ev).1,?_,rfl,?_⟩
  · simp (disch := apply Fusion.ports;decide) [Loaded,FacingPorts,z,Store.put,ports.1,ports.2]
  funext a
  simp [bankRegs,Fusion.reg_saved,z,Store.put,apart]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
