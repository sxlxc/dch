module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamBounds
import Mathlib.Tactic

/-! Adding ray samples leaves all source reads defined with their old values. In particular a second ray can be computed immediately, without a second source archive. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}
open Historical
variable {T : Finset Point} {G : Finset Shortcut} {lo hi : ℝ} {next : Word}
local notation "roof_" => UpperChain (discretize T G)
local notation "ray_" => PointCertificate X T G
variable {cert : PointCertificate X T G} {array : AlignedArray (UpperChain (discretize T G)) lo hi}

local notation "initial_" => InitialEnd X T (discretize T G) G
variable {end_ : InitialEnd X T (discretize T G) G}

variable {V : Finset Point} {tab : CandidateTable X}
local notation "prior_" => SiteEnd X V G
local notation "edited_" => Updated T (discretize T G) G
local notation "old_" => PointCertificate X V G
variable {l m n : SiteEnd X V G} {addr : SiteEnd X V G→ℕ}

variable {k : Storage}

theorem payload_grows (g : Grows h k) (data : payloadAt h i=some p) : payloadAt k i=some p := by
  obtain ⟨a,ptr,base⟩ := has_payload data
  refine payload_at (x:=⟨i,a,p⟩) ⟨g.read ptr,base_copy base ?_⟩
  intro f _
  obtain ⟨_,live,_,_⟩ := base
  exact g.2 _ (Finmap.mem_of_lookup_eq_some live) f

theorem flank_grows (g : Grows h k) (data : payloadAt h i=some p)
    (side : edge h i right adj) :
    Direct.CandidateRead.flank k (.ptr i) (field right)=some (p,adj) := by
  have key := payload_grows g data
  cases adj with
  | none =>
    have empty : read k i (field right)=some .nil := g.read side
    simp [Direct.CandidateRead.flank,key,empty]
  | some v =>
    obtain ⟨j,r,point⟩ := side
    simp [Direct.CandidateRead.flank,key,g.read r,payload_grows g point]

theorem decode_grows {value} (g : Grows h k) (data : Direct.Junction.decode h i=some value) :
    Direct.Junction.decode k i=some value := by
  obtain ⟨p,l,r,key,low,high,rfl⟩ := Shadow.unpack data
  have left : Direct.CandidateRead.flank k (.ptr i) 8=some (p,l) := flank_grows g key low
  have right : Direct.CandidateRead.flank k (.ptr i) 1=some (p,r) := flank_grows g key high
  simp [Direct.Junction.decode,left,right]

theorem Retained.grows (st : Retained h i lo hi dir end_) (g : Grows h k) :
    Retained k i lo hi dir end_ := by
  refine ⟨?_,st.inside,st.pos⟩
  intro c eq
  obtain ⟨j,r,data⟩ := st.prep c eq
  exact ⟨j,g.read r,decode_grows g data⟩

theorem BackedAt.grows (st : BackedAt h addr l) (g : Grows h k) :
    BackedAt k addr l := by
  intro c eq
  obtain ⟨j,r,data⟩ := st c eq
  exact ⟨j,g.read r,decode_grows g data⟩

theorem exit_grows {port} (g : Grows h k) (old : exitSample h port adj) : exitSample k port adj := by
  cases adj with
  | none => exact old
  | some p =>
    obtain ⟨j,v,sample⟩ := old
    exact ⟨j,v,g.sample sample⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
