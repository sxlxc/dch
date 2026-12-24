module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamOpen
import Mathlib.Tactic

/-! Tie the retained-cell probe to the first query of the specific recorded event tree. A stopping tree must publish exactly the paused state, since two distinct old guards cannot coincide. -/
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

def firstQuery : {events : List ev_} → RecordedEvents win_ st ed ps events → Option (PayloadQuery ps st ed)
  | _,.stop .. => none
  | _,.selected (f:=f) .. => some f
  | _,.inverted (f:=f) .. => some f

def RootOf (log : RecordedEvents win_ st ed ps events) (result : List result_) (calls : ℕ)
    (call : PayloadQuery ps st ed) :=
  log.Output result calls ∧ call.answer.2≤calls ∧
    (firstQuery log=some call ∨
      (firstQuery log=none ∧ ∃v : PayloadPause call,result=[.normal st ed v.saved] ∧ calls=call.answer.2))

theorem root_of {log : RecordedEvents win_ st ed ps events}
    (out : log.Output result calls) (width : st.point.1<ed.point.1) :
    ∃call,RootOf log result calls call := by
  cases log with
  | stop =>
    rcases out with ⟨same,_,_⟩|⟨f,v,ord,rows,bands,cost⟩
    · exact (width.ne same).elim
    exact ⟨f,.inr ⟨f,v,ord,rows,bands,cost⟩,cost.ge,.inr ⟨rfl,v,bands,cost⟩⟩
  | @selected _ _ _ _ _ f _ _ _ _ _ left right =>
    have copy := out
    obtain ⟨F,G,m,n,_,_,_,cost⟩ := copy
    exact ⟨f,out,by omega,.inl rfl⟩
  | @inverted _ _ _ _ _ f _ _ _ _ left right =>
    have copy := out
    obtain ⟨F,G,m,n,_,_,_,cost⟩ := copy
    exact ⟨f,out,by omega,.inl rfl⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
