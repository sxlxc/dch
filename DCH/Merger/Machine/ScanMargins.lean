module

public import DCH.Merger.ReestablishPublicationWork
public import DCH.Merger.ScanBoundaryPayload
public import DCH.Merger.Machine.ScanPassCall

/-! Close the stream at the two old exterior handles. A guard
outside the ordinary pass contributes exactly one extra reverse packet.
The inside references are the actual first and last replies. -/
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

local notation "Old" => SiteEnd S V G
variable {p q : SiteEnd S V G} {a : Updated T (discretize T G) G p} {b : Updated T (discretize T G) G q}
  {bands : List (SiteBand S T G)} {z : Expenses}
  {arr : ColumnArray (UpperChain (discretize T G))}

variable {es : List (PhaseEvent S T G)} {s : Sites table p q} {seeds : List StationSeed}
local notation "Node" => Historical.Cell table

variable {m : BandMargins S T G}

structure Router.Borders (r : Router) (value : End → PhaseRef) : Prop where
  left : ∀e : EqEnd,e.point.1=r.lo → value (.equality e)=.known r.left
  right : ∀e : EqEnd,e.point.1=r.hi → value (.equality e)=.known r.right

def Router.prefixAt (r : Router) (x : ℝ) (inside : Option PhaseRef) : List SourcePacket :=
  if r.lo<x then [.reverse (some (.known r.left)) inside] else []

def Router.suffixAt (r : Router) (y : ℝ) (inside : Option PhaseRef) : List SourcePacket :=
  if y<r.hi then [.reverse inside (some (.known r.right))] else []

private theorem endpoint_same {e : EdgeEquality S V G}
    (u w : Updated T U G (.equality e)) (value : End → PhaseRef)
    (model : RoofSite S T U G route.lo route.hi)
    (pos : e.point.1∈Set.Icc route.lo route.hi) :
    packetAt value u.reverseEnd=entryRef value w.current := by
  have level (g : EqEnd) (same : g.point=e.point) :
      e.point.2=roof D e.point.1 := by
    rw [←same]
    exact model.frontier_height g.facing (by rwa [same])
  cases u with
  | equality e f ef =>
    cases w with
    | equality _ g eg =>
      have eq : (SiteEnd.equality f : End)=.equality g :=
        SiteEnd.column_injective (congrArg Prod.fst (ef.trans eg.symm))
      change some (value (.equality f))=some (value (.equality g))
      rw [eq]
    | lost _ above => exact (above.ne' (level f ef)).elim
  | lost e above =>
    cases w with
    | equality _ g eg => exact (above.ne' (level g eg)).elim
    | lost => rfl

theorem prefix_exact (border : route.Borders value)
    (model : RoofSite S T U G route.lo route.hi)
    {margin : Margin p q} (old : route.lo=p.point.1) (hi : q.point.1≤route.hi)
    (left : m.Left margin) (u : Updated T U G q) :
    route.prefixAt q.point.1 (entryRef value u.current)=m.front.map (packetBand value) := by
  cases margin with
  | same p =>
    change m.left=none at left
    simp [Router.prefixAt,old,BandMargins.front,left]
  | inverted i j lt =>
    obtain ⟨e,v,same,eq⟩ := left
    change route.lo=i.point.1 at old
    have lo := old.trans_lt lt
    have read_ := border.left e ((congrArg Prod.fst same).trans old.symm)
    have ref := endpoint_same v u value model ⟨lo.le,hi⟩
    simp only [Router.prefixAt,SiteEnd.point,lo,↓reduceIte,BandMargins.front,eq,List.map_cons,
      List.map_nil,packetBand,ref]
    change _=[BandPacket.reverse (some (value (.equality e))) _]
    rw [read_]

theorem suffix_exact (border : route.Borders value)
    (model : RoofSite S T U G route.lo route.hi)
    {margin : Margin p q} (old : route.hi=q.point.1) (lo : route.lo≤p.point.1)
    (right : m.Right margin) (u : Updated T U G p) :
    route.suffixAt p.point.1 (entryRef value u.current)=m.back.map (packetBand value) := by
  cases margin with
  | same p =>
    change m.right=none at right
    simp [Router.suffixAt,old,BandMargins.back,right]
  | inverted i j lt =>
    obtain ⟨e,v,same,eq⟩ := right
    change route.hi=j.point.1 at old
    have hi := lt.trans_eq old.symm
    have read_ := border.right e ((congrArg Prod.fst same).trans old.symm)
    have ref := endpoint_same v u value model ⟨lo,hi.le⟩
    simp only [Router.suffixAt,SiteEnd.point,hi,↓reduceIte,BandMargins.back,eq,List.map_cons,
      List.map_nil,packetBand,ref]
    change _=[BandPacket.reverse _ (some (value (.equality e)))]
    rw [read_]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
