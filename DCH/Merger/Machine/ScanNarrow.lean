module

public import DCH.Merger.Machine.ScanStreamCall
import Mathlib.Tactic

/-! Only the presence of the exterior margins affects the first
phase. Moving the two bounds into those margins preserves all search
results and every emitted interior packet. -/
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
variable {p q : SiteEnd S V G} {seeds : List StationSeed} {start : StationSeed}

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}


variable {local_ : Router} {l h : ℝ} {pk : PacketStream PhaseRef}

structure Router.Narrows (S T : Finset Point) (G : Finset Shortcut) (r s : Router)
    (l h : ℝ) : Prop where
  side : s.side=r.side
  slots : s.slots=r.slots
  low : r.lo≤s.lo
  high : s.hi≤r.hi
  covers : s.lo≤l ∧ h≤s.hi
  pre : s.lo<l ↔ r.lo<l
  post : h<s.hi ↔ h<r.hi
  left : ∀e : EdgeEquality S T G,e.point.1=s.lo → s.lo=r.lo ∧ s.left=r.left
  right : ∀e : EdgeEquality S T G,e.point.1=s.hi → s.hi=r.hi ∧ s.right=r.right

local notation "nar" => Router.Narrows S T G

theorem Router.Narrows.same (r : Router) (low : r.lo≤l) (high : h≤r.hi) :
    nar r r l h :=
  ⟨rfl,rfl,le_rfl,le_rfl,⟨low,high⟩,Iff.rfl,Iff.rfl,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩

theorem Router.Narrows.cross (s : nar route local_ l h)
    (e : EqEnd) (pos : e.point.1∈Set.Icc local_.lo local_.hi)
    (labels : Option (EdgeLabels × EdgeLabels)) :
    local_.cross (some e.point) labels=route.cross (some e.point) labels := by
  by_cases left : e.point.1=local_.lo
  · obtain ⟨eq,tag⟩ := s.left e left
    simp [Router.cross,show e.point.1≤local_.lo from left.le,
      show e.point.1≤route.lo from (left.trans eq).le,tag]
  have after := pos.1.lt_of_ne (Ne.symm left)
  have outer := s.low.trans_lt after
  by_cases right : e.point.1=local_.hi
  · obtain ⟨eq,tag⟩ := s.right e right
    simp [Router.cross,after.not_ge,outer.not_ge,show local_.hi≤e.point.1 from right.ge,
      show route.hi≤e.point.1 from (right.trans eq).ge,tag]
  have before := pos.2.lt_of_ne right
  have outside := before.trans_le s.high
  simp [Router.cross,after.not_ge,outer.not_ge,before.not_ge,outside.not_ge,s.side]

theorem Router.Narrows.fits (s : nar route local_ l h) (ok : fits_) :
    local_.Fits sta mov value := by
  constructor
  · intro cert i bound eq
    simpa only [Router.choose,s.slots] using ok.pivot cert i bound eq
  · intro e pos z identified
    rw [s.cross e pos]
    exact ok.found e ⟨s.low.trans pos.1,pos.2.trans s.high⟩ z identified

/-- Keep the core verbatim. The two optional packets refer to the
local attachment fields at the exterior ends. -/
def Router.reframe (r : Router) (src : PacketStream PhaseRef) : PacketStream PhaseRef :=
  ⟨src.pre.map fun x => .reverse (some (.known r.left)) (SourcePacket.stop x),
   src.bands,src.post.map fun x => .reverse (SourcePacket.start x) (some (.known r.right))⟩

theorem Router.Narrows.prefix_eq (s : nar route local_ l h) (inside : Option PhaseRef) :
    local_.prefixAt l inside=(route.prefixAt l inside).map
      (fun x => .reverse (some (.known local_.left)) (SourcePacket.stop x)) := by
  unfold Router.prefixAt
  simp only [s.pre]
  split <;> rfl

theorem Router.Narrows.suffix_eq (s : nar route local_ l h) (inside : Option PhaseRef) :
    local_.suffixAt h inside=(route.suffixAt h inside).map
      (fun x => .reverse (SourcePacket.start x) (some (.known local_.right))) := by
  unfold Router.suffixAt
  simp only [s.post]
  split <;> rfl

end DCH.Merger.Physical.PaperReplace.EqualityIndex
