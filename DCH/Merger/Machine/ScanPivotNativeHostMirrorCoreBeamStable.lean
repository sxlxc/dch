module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamCell
import Mathlib.Tactic

/-! Classification and the old guard determine the current color. Two encodings of a retained endpoint agree on the absolute exit by uniqueness along the common geometric ray. -/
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

variable {left right_ : InitialEnd X T (discretize T G) G}
variable {low high prev front tip rest : Word}

variable {arr : ColumnArray (UpperChain (discretize T G))}
variable {a₀ : Updated T (discretize T G) G l} {b₀ : Updated T (discretize T G) G m}

variable {sites : Sites tab l n} {base : Finset ℕ} {bands : List (SiteBand X T G)}

open Direct.Junction OracleArray
variable {xs ys : List ℕ} {sl : Slice (SiteInput X)} {k : Storage}

variable {oldL oldR : PointCertificate X V G}
variable {a₁ : Former oldL T (discretize T G) G} {b₁ : Former oldR T (discretize T G) G}

theorem same_exit (c d : ray_) (eq : c.origin=d.origin) (dir : Bool) :
    SiteInput.exitPoint c dir=SiteInput.exitPoint d dir := by
  obtain ⟨on_,hit,_⟩ := (rayRow d).probe_exit c eq dir
  exact ((rayRow d).probe_exit d rfl dir).2.2 _ on_ hit

theorem unique_color {b c : edited_ l} (eq : kind b.current=kind c.current) (dir : Bool) :
    color dir b.current=color dir c.current := by
  cases b with
  | lost | equality => cases c <;> rfl
  | selected z x =>
    cases c with
    | selected _ y =>
      cases x with
      | inverted =>
        cases y with
        | inverted => rfl
        | retains => norm_num [Updated.current,Former.endpoint,kind] at eq
      | retains c ep =>
        cases y with
        | inverted => norm_num [Updated.current,Former.endpoint,kind] at eq
        | retains d same => exact congrArg some (same_exit c d (ep.symm.trans same) dir)

theorem Record.retarget
    {a a' : edited_ l} {b b' : edited_ m}
    (shots : Record h tip prev front p a.current b.current)
    (le : kind a.current=kind a'.current) (ri : kind b.current=kind b'.current) :
    Record h tip prev front p a'.current b'.current := by
  obtain ⟨red,blue,data,low,high⟩ := shots
  rw [unique_color le] at low
  rw [unique_color ri] at high
  exact ⟨red,blue,data,low,high⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
