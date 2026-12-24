module

public import DCH.Merger.SourceFaceWrites
public import DCH.Merger.Machine.SourceFaceProbe
import Mathlib.Tactic

/-! A two-slot index on the source shells. The stored point is a pointer to a row in the linked clipped chain. Its list views describe the row's incident threads for the proof. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open SourceFace
variable {slots : SourceFace.Slots} {i : ℕ} {aux : ReverseFingers}

def PortIndex (xs : List Cell) (T : Finset Point) (H : Finset Shortcut) (slots : SourceFace.Slots) : Prop :=
  ∀u w,Sweep.SourceEdge xs u w → u.point.1<w.point.1 →
    ∀p,(slots u.addr).Has p ↔ p∈ClippedChain T H ∧ Contact u.point w.point p

theorem source_adjacent (points : xs.map Cell.point=UpperChain T) (arc : Sweep.SourceEdge xs u w)
    (lt : u.point.1<w.point.1) : Adjacent (upperVertices T) u.point w.point := by
  have m := arc.edge
  unfold Sweep.model at m
  rw [points] at m
  exact SourceFace.adjacent m lt

theorem source_order (points : xs.map Cell.point=UpperChain T) : sortedCells xs :=
  (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp
    (show Sorted (xs.map Cell.point) from points.symm ▸ upperChain_increasing T)

def RowViews (T : Finset Point) (H : Finset Shortcut) (thread : Point → Incident) :=
  ∀p∈ClippedChain T H,Located (UpperChain (discretize T H)) p (thread p)

theorem row_views (T : Finset Point) (H : Finset Shortcut) : ∃thread,RowViews T H thread := by
  have read_ (p : Point) (m : p∈ClippedChain T H) :=
    SourceFace.located (D:=UpperChain (discretize T H)) (p:=p)
      (by simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain] using m)
  choose! u hu using read_
  exact ⟨u,hu⟩

/-- This is the view of the two pointer loads in the reverse reader. -/
def PortIndex.Linked (aux : ReverseFingers) (T : Finset Point) (H : Finset Shortcut)
    (slots : SourceFace.Slots) :=
  ∃thread,RowViews T H thread ∧ ∀i,aux.edge i=(slots i).pointer.map thread

theorem PortIndex.raw (valid : PortIndex xs T H slots) (points : xs.map Cell.point=UpperChain T)
    (linked : PortIndex.Linked aux T H slots) (arc : Sweep.SourceEdge xs u w) (lt : u.point.1<w.point.1) :
    RawFinger aux H T u w := by
  intro q pos height present
  have edge := source_adjacent points arc lt
  have cq : Contact u.point w.point q := ⟨⟨pos.1.le,pos.2⟩,height⟩
  obtain ⟨z,vz,cz,_⟩ := SourceFace.reach edge cq present
  obtain ⟨p,read,held⟩ := Ports.has_pointer ((valid u w arc lt z).mpr ⟨vz,cz⟩)
  obtain ⟨vp,cp⟩ := (valid u w arc lt p).mp held
  obtain ⟨thread,views,fields⟩ := linked
  obtain ⟨cur,located⟩ := contact_cursor edge vp cp cq present (views p vp)
  exact ⟨cur,thread p,by rw [fields,read];rfl,located⟩

def newPorts (heap : Storage) (root : ℕ) (get : Point → EdgeNames) (ps : List Point) :
    TimeM ℕ SourceFace.Slots := edit (sourceKey heap root get) true SourceFace.empty ps

theorem newPorts_spec (path : Thread heap root xs) (points : xs.map Cell.point=UpperChain T)
    (tag : ∀p∈UpperChain (discretize T H),NamesAt xs p (get p)) :
    let ps := UpperChain (discretize T H)
    let out := newPorts heap root get ps
    PortIndex xs T H out.ret ∧ out.time=96*ps.length+1 := by
  refine ⟨?_,edit_time ..⟩
  intro u w arc lt v
  have row (q) : q∈UpperChain (discretize T H) ↔ q∈ClippedChain T H := by
    rw [mem_upperChain,upperVertices,discretize_exact];rfl
  have hit (q) (m : q∈UpperChain (discretize T H)) := sourceKey_iff path (source_order points) arc lt (tag _ m)
  have ok := insert_spec (k:=u.addr) (slots:=SourceFace.empty)
    (contact_limit (source_adjacent points arc lt) H) (fun _ h => by simp [Ports.Has,SourceFace.empty] at h)
    (fun q m eq => ⟨(row _).mp m,(hit _ m).mp eq⟩) v
  refine ok.trans ?_
  simp only [Ports.Has,SourceFace.empty,reduceCtorEq,false_or]
  exact ⟨fun h => ⟨(row _).mp h.1,(hit _ h.1).mp h.2⟩,
    fun h => ⟨(row _).mpr h.1,(hit _ ((row _).mpr h.1)).mpr h.2⟩⟩

end ClipAccess

end DCH.Merger.Physical.PaperReplace
