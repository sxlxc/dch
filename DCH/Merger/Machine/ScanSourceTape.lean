module

public import DCH.Merger.ScanContact
public import DCH.Merger.Machine.ScanSourceColumns

/-! The two vertex labels visible to a stopped cursor. The tape is
the edge view of these rows, with the terminal vertex repeated. It is
a representation predicate on the stored labels, never a construction
performed at every scan. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay CertificateDifference Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {G : Finset Shortcut} {L : List Point} {q : Point}
  {xs ys : List Physical.Cell} {a b : Physical.Cell}

structure EdgeLabels where
  left : EdgeNames
  right : EdgeNames
  last : ℝ

def EdgeLabels.choose (l : EdgeLabels) (x : ℝ) := if x=l.last then l.right else l.left

/-- Ghost view of the current row and its successor. Both are read by
the comparison that fetched the corresponding edge's two points. -/
def edgeView (L : List Point) (labels : List EdgeNames) (len : L.length=labels.length) :
    EdgeTape L EdgeLabels :=
  ⟨Array.ofFn fun i : Fin L.length =>
    let j := min (i.val+1) (L.length-1)
    have bound : j<L.length := by unfold j;omega
    ⟨labels[i.val]'(by omega),labels[j]'(by omega),L[j].1⟩,
    by simp⟩

structure OriginTape (xs : List Physical.Cell) (t : EdgeTape L EdgeLabels) : Prop where
  at_ : ∀i hi, let e := edgeAt L i hi
                let x := t.atEdge i hi
                x.last=e.r.1 ∧ NamesAt xs e.l x.left ∧ NamesAt xs e.r x.right

theorem edgeView_source {labels : List EdgeNames} (ok : List.Forall₂ (NamesAt xs) L labels) :
    OriginTape xs (edgeView L labels ok.length_eq) := by
  have len := ok.length_eq
  constructor
  intro i hi
  simp only [EdgeTape.atEdge,edgeView,Array.getElem_ofFn,edgeAt]
  exact ⟨trivial,ok.get hi (by omega),ok.get (i:=min (i+1) (L.length-1)) (by omega) (by omega)⟩

theorem label_coverage (src : List Physical.Cell) (ps : List Point)
    (ord : sortedCells src) (up : sortedView ps) :
    let labels := labelView src ps
    (∃len,OriginTape src (edgeView ps labels.ret len)) ∧
      labels.ret.length=ps.length ∧ labels.time≤8*src.length+12*ps.length+1 := by
  obtain ⟨ok,cost⟩ := labelView_exact src ps ord up
  exact ⟨⟨_,edgeView_source ok⟩,ok.length_eq.symm,cost⟩

variable {t : EdgeTape L EdgeLabels} {z : EdgeLabels}

/-- The source result is fixed by the geometry. The two shell addresses
are read from the vertex labels and require only one endpoint test. -/
theorem OriginTape.identify (src : OriginTape xs t) (sub : ∀p∈L,p∈upperClosure T)
    (actual : t.At q z) (pair : Sweep.SourceEdge xs a b)
    (s : Adjacent (upperVertices T) a.point b.point) (col : q.1∈Set.Ioo a.point.1 b.point.1)
    (height : q.2=edgeHeight a.point b.point q.1) :
    z.choose q.1=namesOf a b := by
  obtain ⟨i,hi,on_,rfl⟩ := actual
  obtain ⟨last,left,right⟩ := src.at_ i hi
  have loc := edgeAt_sample sub s col height on_
  rw [EdgeLabels.choose,last]
  unfold Edge.sampleColumn at loc
  split
  next eq =>
    rw [ite_eq_left eq] at loc
    exact right _ _ pair loc
  next ne =>
    rw [ite_eq_right ne] at loc
    exact left _ _ pair loc

end DCH.Merger.Physical.PaperReplace.EqualityIndex
