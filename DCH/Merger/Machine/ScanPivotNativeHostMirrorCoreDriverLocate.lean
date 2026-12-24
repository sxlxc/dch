module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamAccount
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverReload
import Mathlib.Tactic

/-! Obtain the station carrying a suspended splitter directly from the top descriptor or the interval root. -/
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


def seekLeft : Code := .seq (load 134 2 135) (.seq (load 135 7 136) leftGuard)

theorem CellAt.seek_left
    (cell : CellAt s.heap xs addr (s.reg 60) cellL_ cellR_ tip (s.reg 134))
    (null : s.reg 5=.nil) :
    ∃t,(seekLeft.code 5).Runs s t 6 s.size ∧ t.heap=s.heap ∧ t.reg 136=.ptr (addr lc_) ∧
      ∀j : Reg,j.val<135 → t.reg j=s.reg j := by
  obtain ⟨front,prev,low,high,p,⟨data⟩,record,left⟩ := cell.data
  obtain ⟨red,blue,⟨d⟩,r,b⟩ := record
  let u := s.put 135 front
  let w := u.put 136 prev
  let y := w.put 136 (.ptr (addr lc_))
  have a : (load 134 2 135 : Code).exec s=some u := read_exec d.port d.guard
  have b : (load 135 7 136 : Code).exec u=some w := read_exec data.port data.prev
  have c : leftGuard.exec w=some y := left_guard left rfl null rfl
  have run : seekLeft.exec s=some y := by simp only [seekLeft,Script.exec,a,Option.bind_some,b,c]
  refine ⟨y,(seekLeft.sound 5 run).1,rfl,rfl,?_⟩
  intro j lt
  have l : j≠135 := by intro e;subst j;contradiction
  have r : j≠136 := by intro e;subst j;contradiction
  simp [y,w,u,PointerMachine.Store.put,l,r]

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
