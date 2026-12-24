module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCanopy
import Mathlib.Tactic

/-! Every reverse cell lies wholly on one side of the covered replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}


namespace Cover
variable (m : Cover S V T H L view left right)
include m

theorem far_forward (e : EdgeEquality S V H) :
    e.point.1 < left.1 ∨ right.1 < e.point.1 := by
  obtain ⟨i,eq⟩ := m.cross e
  rw [←eq]
  exact m.reverse_far i

theorem wing (d : Bool) : ReverseWing view V T left right d := ⟨m.valid,m.west,m.east⟩

def eastward (x : ℝ) := decide (right.1 < x)

omit m in
theorem before {x : ℝ} (away : x < left.1 ∨ right.1 < x) :
    ReverseWing.Before (d:=eastward (right:=right) x) (l:=left) (r:=right) x := by
  unfold ReverseWing.Before eastward
  by_cases lt : right.1 < x
  · simp [lt]
  simpa [lt] using away.resolve_right lt

theorem low_on {x : ℝ} (col : x ∈ Icc left.1 right.1) (span : Spans (UpperChain S) x) :
    roof (UpperChain S) x ≤ roof (UpperChain (discretize V H)) x := by
  have roofS : (x,roof (UpperChain S) x) ∈ upperClosure S := closure_iff_roof.mpr ⟨span,le_rfl⟩
  have low := m.above roofS col
  have chord := (convex_upperClosure V).segment_subset
    (m.valid.old_left_link m.west).1.1 (m.valid.old_right_link m.east).2.1.1
    (chord_graph m.lt col)
  have both : (x,roof (UpperChain S) x) ∈ upperClosure V := closure_iff_roof.mpr
    ⟨(closure_iff_roof.mp chord).1, low.le.trans (closure_iff_roof.mp chord).2⟩
  have clipped := (clipped_classification m.former.front roofS).1.mpr both
  rw [←discretize_exact] at clipped
  exact (closure_iff_roof.mp clipped).2

theorem straddling {e f : EdgeEquality S V H} (lt : e.point.1 < f.point.1)
    (sign : ∀ x ∈ Ioo e.point.1 f.point.1,
      roof (UpperChain (discretize V H)) x < roof (UpperChain S) x) :
    ∃ d, ReverseWing.Before (d:=d) (l:=left) (r:=right) e.point.1 ∧
      ReverseWing.Before (d:=d) (l:=left) (r:=right) f.point.1 := by
  rcases m.far_forward e with ll|rr
  · rcases m.far_forward f with small|big
    · exact ⟨false,ll,small⟩
    have span := span_between e.inner f.inner ⟨ll.le,(m.lt.trans big).le⟩
    exact ((sign _ ⟨ll,m.lt.trans big⟩).not_ge (m.low_on ⟨le_rfl,m.lt.le⟩ span)).elim
  exact ⟨true,rr,rr.trans lt⟩

def forward (e : EdgeEquality S V H) : EdgeEquality S T H :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,by rw [m.same];exact e.facing⟩

def backward (e : EdgeEquality S T H) : EdgeEquality S V H :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,by rw [←m.same];exact e.facing⟩

def across (e : EdgeEquality V S L) : EdgeEquality T S L :=
  (m.wing (eastward (right:=right) e.point.1)).crossing e (before (m.reverse_far e))

def previous (e : EdgeEquality T S L) : EdgeEquality V S L :=
  ⟨e.point,e.l,e.r,m.restore e,e.along,e.column,e.facing⟩

def chosen (c : PointCertificate S V H) : PointCertificate S T H :=
  ⟨c.origin,c.rays,by rw [m.same];exact c.inside,c.leftTime,c.rightTime,c.leftPos,c.rightPos,
    by rw [m.same];exact c.leftExit,by rw [m.same];exact c.rightExit⟩

theorem clear (c : PointCertificate V S L) :
    c.origin.1 < left.1 ∨ right.1 < c.origin.1 :=
  m.far (interior_subset c.inside).1 (RoofSite.vertex_height c.rays.vertex)

def opposite (c : PointCertificate V S L) : PointCertificate T S L :=
  (m.wing (eastward (right:=right) c.origin.1)).selected c (before (m.clear c))

end Cover

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
