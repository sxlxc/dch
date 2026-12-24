module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamAccount
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamStable
import Mathlib.Tactic

/-! Align the finite sample stack with the full phase account, including its exact subdivision into children and the rounds charged per historical cell. The argument uses exit uniqueness and actual classification reads. -/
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

variable {root head_ : Word}
variable {a' : Updated T (discretize T G) G l} {out : List (SiteBand X T G)}

inductive Ledger (h : Storage) (xs : List ℕ) (node : prior_→ℕ) (tab : CandidateTable X) (root : Word) :
    {p q : prior_} → (s : Sites tab p q) → edited_ p → List (SiteBand X T G) →
       Expenses → List ev_ → Word → Word → Prop
  | done (p : prior_) (a : edited_ p) (tip) :
      Ledger h xs node tab root (.done p) a [] ⟨0,0,0,0,0,0⟩ [] tip tip
  | step {p q r : prior_} {cell : Historical.Cell tab p q} {tail : Sites tab q r}
      {a : edited_ p} {b : edited_ q} {front back tip middle last c d first later}
      (head : Historical.Step win_ cell a b front)
      (paid : Historical.CellCost win_ head c first)
      (here : CellAt h xs node root a b tip middle)
      (rest : Ledger h xs node tab root tail b back d later middle last) :
      Ledger h xs node tab root (.step cell tail) a (front++back) (c.join d) (first++later) tip last

theorem Refreshed.ledger
    (ref_ : Refreshed h loc addr tab sites a₀ arr bands base low high prev front tip head_)
    {pass : Historical.Pass win_ sites a' arr out}
    (account : Historical.Account win_ pass expense events)
    (model : RoofSite X T (discretize T G) G l.point.1 n.point.1)
    (valid : ∀x∈Icc l.point.1 n.point.1,arr.Valid x)
    (start : kind a₀.current=kind a'.current)
    (links : ∀p∈l::sites.records,Link h xs addr p) (left : LeftAt h root prev (addr l)) :
    Ledger h xs addr tab root sites a' out expense events tip head_ := by
  induction account generalizing base low high prev front tip bands with
  | done =>
    cases ref_
    exact .done ..

  | @step _ _ _ _ _ _ p q r cell tail arr a b _ head _ paid _ ih =>
    cases ref_ with
    | @step _ _ _ _ _ _ b' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ data fresh test link prior shots rest =>
      have range : q.point.1∈Icc p.point.1 r.point.1 := ⟨cell.width.le,tail.order⟩
      have eq : kind b'.current=kind b.current :=
        (status_exact model arr (valid _ range) range b').symm.trans (status_exact model arr (valid _ range) range b)
      have validR (x) (m : x∈Icc q.point.1 r.point.1) :=
        arr.valid_right (valid _ range) (valid x ⟨cell.width.le.trans m.1,m.2⟩) m.1
      refine .step head paid ⟨links _ List.mem_cons_self,links _ (.tail _ List.mem_cons_self),
        ⟨_,_,_,_,_,⟨data⟩,shots.retarget start eq,left⟩⟩ ?_
      rw [ColumnArray.align_spec] at ih
      exact ih rest (model.restrict cell.width.le le_rfl) validR eq
        (fun z m => links _ (.tail _ m)) (.inr ⟨_,data.port,data.guard⟩)

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
