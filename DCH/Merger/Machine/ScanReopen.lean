module

public import DCH.Merger.DispatchExpenses
public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanOpenCost

/-! Classification at the splitter pivot of a reopened suspended
cell. One vertical split supplies both the height comparison and the
two child outer ranges. The selected guard is read by the same offset. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay OracleArray Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "W" => sharpWindows S (discretize T G)
local notation "End" => SiteEnd S T G
local notation "EqEnd" => EdgeEquality S T G
local notation "Event" => PhaseEvent S T G
local notation "Input" => SiteInput S
local notation "Reply" => ScanReply EdgeLabels EdgeLabels
variable {sta : EdgeTape (UpperChain S) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels}
  {value : SiteEnd S T G → PhaseRef}

local notation "IE" => InitialEnd S T (discretize T G) G
local notation "D" => UpperChain (discretize T G)
local notation "sorted" => upperChain_increasing (discretize T G)
variable {route : Router} {base : ColumnArray (UpperChain S)} {validBase : ∀x,base.Valid x}
local notation "fits_" => Router.Fits route sta mov value

variable {K : Finset Shortcut} {p q : PointCertificate S V K} {s : PayloadState S}
  {a : Former p T (discretize T G) G} {b : Former q T (discretize T G) G}
  {bands : List (SiteBand S T G)} {z : Expenses}
local notation "row_" j => Slice.get (PayloadState.rows s) (StoredOpening.i j) (StoredOpening.bound j)

def Router.pivot (r : Router) (i : ℕ) (v : Point) (y : ℝ) : Option (Option PhaseRef) :=
  if y<v.2 then some none else (r.choose i).map some

theorem reopened_pivot (fit : fits_) {i : ℕ} {hi : i<s.rows.size} {u : IE}
    (frame : CandidateFrame table a.endpoint.point b.endpoint.point s.rows)
    (decision : Classification (s.rows.get i hi) u)
    (o : AlignedArray D a.endpoint.point.1 b.endpoint.point.1)
    (pos : u.point.1∈Set.Icc a.endpoint.point.1 b.endpoint.point.1)
    (span : Spans D u.point.1) :
    route.pivot (s.rows.first+i) (s.rows.get i hi).p
      (o.split sorted _ pos).vertical.2=some (entryRef value u) := by
  obtain ⟨col,on_⟩ := o.cut_vertical sorted pos span
  have height := ((graph_roof sorted _).mp on_).2
  rw [col] at height
  rw [Router.pivot,height]
  cases decision with
  | inverted gt =>
    simp only [InitialEnd.point,entryRef,gt,↓reduceIte]
  | inside c same =>
    have found := fit.atIndex frame.backing same
    have inside := c.inside
    rw [←discretize_exact] at inside
    have less := (interior_iff_roof.mp inside).2
    simp only [InitialEnd.point,SiteEnd.point,entryRef,←same,less.not_gt,↓reduceIte,found,Option.map_some]

inductive ResumeCall (route : Router) (sta : EdgeTape (UpperChain S) EdgeLabels)
    (mov : EdgeTape (UpperChain (discretize T G)) EdgeLabels)
    (base : ColumnArray (UpperChain S)) (valid : ∀x,base.Valid x) (table : CandidateTable S)
    {p q : PointCertificate S V K} (s : PayloadState S) :
    (a : Former p T (discretize T G) G) → (b : Former q T (discretize T G) G) →
    AlignedArray D a.endpoint.point.1 b.endpoint.point.1 → Option PhaseRef → Option PhaseRef →
      List (SiteBand S T G) → List SourcePacket → ℕ → Prop
  | held (c d : PointCertificate S T G) (left : p.origin=c.origin) (right : q.origin=d.origin)
      (log : RecordedEvents W (.selected c) (.selected d) s events)
      (rows : SliceRows c.origin d.origin s.rows) (frame : CandidateFrame table c.origin d.origin s.rows)
      (o : AlignedArray D c.origin.1 d.origin.1)
      (run : treeRun route sta mov log rows frame (frame.aligned rows o.width base valid)
        o l r resultList ps ticks) :
    ResumeCall route sta mov base valid table s (.retains c left) (.retains d right) o (some l) (some r)
      ((resultList.map StoredBand.band).map .ordinary) ps (ticks+4)
  | split {a : Former p T U G} {b : Former q T U G} (inv : a.red=none ∨ b.blue=none) (op : StoredOpening a b s) (u : IE)
      (o : AlignedArray D a.endpoint.point.1 b.endpoint.point.1)
      (same : u.point=(s.rows.get op.i op.bound).p)
      (pos : u.point.1∈Set.Icc a.endpoint.point.1 b.endpoint.point.1)
      (pick : route.pivot (s.rows.first+op.i) (s.rows.get op.i op.bound).p
        (o.split sorted _ pos).vertical.2=some pivot)
      (left : OpenCall route sta mov base valid table a.endpoint.point u.point (s.rows.left (op.i+1) op.bound)
        (o.split sorted _ pos).left l pivot resultList xs m)
      (right : OpenCall route sta mov base valid table u.point b.endpoint.point (s.rows.right (op.i+1) op.bound)
        (o.split sorted _ pos).right pivot r H ys n) :
    ResumeCall route sta mov base valid table s a b o l r (resultList++H) (xs++ys)
      (op.work+(o.split sorted _ pos).work+m+n+18)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
