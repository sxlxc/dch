module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverProvision
import Mathlib.Tactic

/-! Construct the suspended index book for every selected pair of a directional archive. -/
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

open OracleArray.ProbeTree OracleArray.ProbeTree.Junction Direct.Junction.Ordinary
variable {ix : Ordinary.Index} {spent : ℕ} {nowL nowR : PointCertificate X T G}
variable {sameL : oldL.origin=nowL.origin} {sameR : oldR.origin=nowR.origin}
local notation "lc_" => SiteEnd.selected oldL
local notation "rc_" => SiteEnd.selected oldR
local notation "cellL_" => Updated.selected oldL a₁
local notation "cellR_" => Updated.selected oldR b₁
variable {saved : Archived tab (.selected oldL) (.selected oldR)}
local notation "ys_" => (segmentOf xs saved.saved.rows)
local notation "before_" => (Direct.Junction.evaluate s.heap (some oldL.right) (some oldR.left))
local notation "deposit_" => (1000*Ordinary.credit ix spent (numericToken saved.saved))

open Dynamic OracleArray.ProbeTree.Replay
variable {ps : PayloadState X} {op : StoredOpening a₁ b₁ ps}

local notation "win_" => sharpWindows X (discretize T G)
local notation "ev_" => PhaseEvent X T G
local notation "result_" => StoredBand X T G
variable {events : List (PhaseEvent X T G)} {result : List (StoredBand X T G)}
  {calls : ℕ} {st ed : SiteEnd X T G}

variable {expense : Expenses}
local notation "route_" => (Direct.Junction.evaluate s.heap (some oldL.right) (some oldR.left))


open EqualityIndex.Pivot.Shared.Incremental
variable {rays : (SiteEnd X V G) → Word × Word} {batch : List (SiteEnd X V G)} {fee peak remaining seed : ℕ}

/-- Build every suspended selected-pair index in a directional certificate.
The seed queue comes from the initial certificate trace. -/
theorem provision (mem : Direct.Junction.Memory h loc tab xs)
    (supply : Supply h xs addr rays (l::sites.records))
    (init : SeedQueue tab (Exchange.inside sites) seed) :
    Provisioned h loc xs addr rays sites seed := by
  induction sites generalizing seed h with
  | done p =>
    cases init
    exact ⟨_,_,_,_,.stop _ _,.refl h,mem,(fun _ _ => .stop p),by simp [ArchiveSpace.forwardRows,Sites.records],
      le_rfl,by simp [ArchiveSpace.forwardRows,Sites.records]⟩
  | @step p q r head tail ih =>
    cases head with
    | reverse e f w old =>
      have next_ := ih mem supply.tail init
      exact (Nat.zero_add seed) ▸ Provisioned.skip (a:=0) (cell:=.reverse e f w old) next_ (.inl rfl)
    | forward p q arc sound width =>
      cases init with
      | @cons _ _ m n _ _ first more =>
        by_cases border : (Historical.signal p).crossing=true ∨ (Historical.signal q).crossing=true
        · exact Provisioned.skip (a:=m) (ih mem supply.tail more) border
        cases p with
        | equality => exact (border (.inl rfl)).elim
        | selected a =>
          cases q with
          | equality => exact (border (.inr rfl)).elim
          | selected b =>
            exact Provisioned.selected mem supply first (fun _ v ok => ih ok v more)

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
