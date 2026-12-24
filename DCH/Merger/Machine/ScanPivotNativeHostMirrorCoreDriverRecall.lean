module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverLocate
import Mathlib.Tactic

/-! Recover a suspended probe after the splice using the saved station, its allocation frame and the current source interval. -/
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


variable {rootWord parked : Word} {priorHeap : Storage} {excluded : Finset ℕ}

def fetchFinger : Routine R F := .seq 5 (seekLeft.code 5) (Driver.reload.code 5)

theorem CellAt.fetchFinger_runs
    (cell : CellAt s.heap xs addr (s.reg 60) cellL_ cellR_ tip (s.reg 134))
    (mem : Direct.Junction.Memory s.heap loc tab xs) (null : s.reg 5=.nil)
    (ready : Loaded ys_ ix spent (numericToken saved.saved))
    (slot : Driver.Slot s.heap (addr lc_) ix rootWord parked)
    (history : Driver.Parked priorHeap excluded ys_ ix rootWord parked)
    (unchanged : Driver.Frame excluded priorHeap s.heap) :
    ∃t,fetchFinger.Runs s t 10 s.size ∧ t.heap=s.heap ∧
      (∀j : Reg,j.val<135 → t.reg j=s.reg j) ∧ Driver.At t ys_ ix.finger ∧
      Driver.Stored t.heap ys_ (.rise ix.tree) rootWord := by
  obtain ⟨u,found,same,at_,regs⟩ := cell.seek_left null
  have win := mem.slice saved.frame.backing
  obtain ⟨t,run,keep,state,stored⟩ := Driver.Slot.read_at (s:=u) (same ▸ slot) at_
    history ready (same ▸ unchanged) (same ▸ win.segment)
  have both := Routine.seq_runs 5 found run
  have size : u.size=s.size := congrArg (fun h => h.keys.card) same
  refine ⟨t,both.mono le_rfl (by simp [size]),keep.heap.trans same,
    fun j lj => (keep.regs j (.inl (by omega))).trans (regs j lj),state,?_⟩
  rw [keep.heap]
  exact stored

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
