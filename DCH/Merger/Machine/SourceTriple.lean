module

public import DCH.Merger.SourceFaceSelect
public import DCH.Merger.Machine.SourceFaceIndex
import Mathlib.Tactic

/-! The two fields on each of the left, pivot and right shells contain exactly the local clipped contacts after filtering at the right anchor. -/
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

variable {m : Cell} {edge : Point → Option CutGuard}

structure Triple (xs : List Cell) (T : Finset Point) (u m w : Cell) : Prop where
  points : xs.map Cell.point=UpperChain T
  left : Sweep.SourceEdge xs u m
  right : Sweep.SourceEdge xs m w
  before : u.point.1<m.point.1
  after : m.point.1<w.point.1
  inside : ∀x∈Icc u.point.1 w.point.1,InnerSpan (UpperChain T) x

def values (s : SourceFace.Ports) := s.first.toList++s.second.toList

theorem read_values {s : SourceFace.Ports} : p∈values s ↔ s.Has p := by
  simp [values,SourceFace.Ports.Has]

def readThree (slots : SourceFace.Slots) (u m w : Cell) :=
  (values (slots u.addr)++values (slots m.addr)++values (slots w.addr)).filter
    fun p => decide (p.1∈Icc u.point.1 w.point.1)

theorem Triple.next (tr : Triple xs T u m w) :
    ∃z,Sweep.SourceEdge xs w z ∧ w.point.1<z.point.1 := by
  have lt := tr.before.trans tr.after
  obtain ⟨p,mq,gt⟩ := (tr.inside _ ⟨lt.le,le_rfl⟩).2
  rw [←tr.points] at mq
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mq
  obtain ⟨pre,tail,split⟩ := List.append_of_mem tr.right.members.2
  have ord := source_order tr.points
  rw [split] at ord mz
  obtain ⟨_,tl,cross⟩ := List.pairwise_append.mp ord
  cases tail with
  | nil =>
    rcases List.mem_append.mp mz with earlier|here
    · exact (gt.asymm (cross _ earlier _ List.mem_cons_self)).elim
    obtain rfl := List.mem_singleton.mp here
    exact (lt_irrefl _ gt).elim
  | cons b tail =>
    exact ⟨b,⟨pre,b::tail,split,rfl⟩,(List.pairwise_cons.mp tl).1 _ List.mem_cons_self⟩

theorem Triple.contacts (tr : Triple xs T u m w) (index : Extents T H old)
    (stored : PortIndex xs T H slots) :
    Contacts T H u.point.1 w.point.1 (readThree slots u m w) := by
  obtain ⟨z,arc,late⟩ := tr.next
  intro p
  simp only [readThree,List.mem_filter,decide_eq_true_eq,List.mem_append,read_values,
    stored u m tr.left tr.before,stored m w tr.right tr.after,stored w z arc late]
  constructor
  · rintro ⟨((a|a)|a),pos⟩ <;> exact ⟨a.1,pos⟩
  rintro ⟨vert,pos⟩
  have h {l r : Point} := on_source (l:=l) (r:=r) index vert (tr.inside _ pos)
  refine ⟨?_,pos⟩
  rcases lt_or_ge p.1 m.point.1 with l|l
  · exact .inl (.inl ⟨vert,h (source_adjacent tr.points tr.left tr.before) ⟨pos.1,l⟩⟩)
  rcases pos.2.eq_or_lt with eq|lt
  · exact .inr ⟨vert,h (source_adjacent tr.points arc late) ⟨eq.ge,eq.trans_lt late⟩⟩
  · exact .inl (.inr ⟨vert,h (source_adjacent tr.points tr.right tr.after) ⟨l,lt⟩⟩)

end ClipAccess

end DCH.Merger.Physical.PaperReplace
