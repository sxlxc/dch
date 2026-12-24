module

public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanReopen

/-! Resume a suspended site and emit its ordered packets.
The old opening query, the pivot split and the two branches are
charged to the same reopening account. -/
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

theorem resume_call (fit : fits_) (valid : ∀x,base.Valid x)
    {u : ResumeRun W s a b bands}
    (paid : ResumeExpenses W s u z) (rows : SliceRows a.endpoint.point b.endpoint.point s.rows)
    (frame : CandidateFrame table a.endpoint.point b.endpoint.point s.rows)
    (o : AlignedArray D a.endpoint.point.1 b.endpoint.point.1)
    (low : route.lo≤a.endpoint.point.1) (high : b.endpoint.point.1≤route.hi)
    (domain : ∀x∈Set.Icc route.lo route.hi,Spans D x) :
    ∃t, ResumeCall route sta mov base valid table s a b o
      (entryRef value a.endpoint) (entryRef value b.endpoint) bands (bands.map (packetBand value)) t ∧
      t≤frontWork z+o.credit+13 := by
  cases paid with
  | retained c d ep eq run es log ord output =>
    obtain ⟨time,work,limit⟩ := tree_run fit output ord rows frame (frame.aligned rows o.width base valid) o low high
    rw [List.map_map (g:=packetBand value),List.map_map (g:=(packetBand value ∘ SiteBand.ordinary))]
    change time≤_+o.credit+_+117*es.length+9 at limit
    exact ⟨time+4,.held c d ep eq log rows frame o work,by dsimp only [frontWork];omega⟩
  | @reopened F H m n a b inv op t cl l r left right =>
    have same : t.point=(s.rows.get op.i op.bound).p := by
      cases cl with
      | inside _ eq => exact eq
      | inverted => rfl
    have pos : t.point.1∈Set.Icc a.endpoint.point.1 b.endpoint.point.1 := by
      rw [same]
      exact rows.contained _ (by rw [←s.rows.atIndex];exact List.getElem_mem _)
    have lo := low.trans pos.1
    have hi := pos.2.trans high
    have pick := reopened_pivot fit frame cl o pos (domain _ ⟨lo,hi⟩)
    obtain ⟨lr,rr⟩ := rows.split op.bound
    obtain ⟨la,ra⟩ := frame.ssplit op.i op.bound
    rw [←same] at lr rr la ra
    obtain ⟨tl,run₁,paid₁⟩ := open_call fit valid left lr la (o.split sorted _ pos).left low hi
    obtain ⟨tr,run₂,paid₂⟩ := open_call fit valid right rr ra (o.split sorted _ pos).right lo high
    have charge := o.cut_cost sorted pos
    rw [List.map_append]
    refine ⟨_,.split inv op t o same pos pick run₁ run₂,?_⟩
    dsimp only at charge
    dsimp only [frontWork,Expenses.reopen,Expenses.join] at paid₁ paid₂ ⊢
    omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
