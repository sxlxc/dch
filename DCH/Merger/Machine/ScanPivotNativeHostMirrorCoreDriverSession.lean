module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverStage
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverRevisit
import Mathlib.Tactic

/-! Charge a cell installation and the next search to a single evolving search state. -/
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
variable {initial : ℕ}

theorem CellAt.run_resident
    (cell : CellAt s.heap xs addr (s.reg 60) cellL_ cellR_ tip (s.reg 134))
    (mem : Direct.Junction.Memory s.heap loc tab xs) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (res : Driver.Resident s.heap base ys_ (addr lc_) lc_ rc_ saved.saved ix spent)
    {sound width} {step : Historical.Step win_ (.forward lc_ rc_ saved sound width) cellL_ cellR_ bands}
    (paid : Historical.CellCost win_ step expense events) :
    ∃t n due,revisit.Runs s t (1000*n+40) s.size ∧ t.heap=s.heap ∧
      (∀j : Reg,j.val<135 → t.reg j=s.reg j) ∧
      (∃root body,Driver.Slot t.heap (addr lc_) ix root body ∧ Driver.Stored t.heap ys_ (.rise ix.tree) root) ∧
      Response s.heap loc ys_ ix saved.saved a₁ b₁ bands t n due ∧
      1000*n+40+due≤deposit_+20000000*expense.rounds+40 := by
  obtain ⟨_,_,_,slot,park,frame⟩ := res.parked
  obtain ⟨t,n,due,go,heap,keep,tree,ans,cost⟩ :=
    cell.revisit_runs mem null zero res.loaded slot park frame paid
  exact ⟨t,n,due,go,heap,keep,⟨_,_,heap ▸ slot,tree⟩,ans,cost⟩

/-- Create this cell once. For every later edit framed at its station,
charge the scheduled query to those same physical nodes. The intermediate
search credit cancels between the two calls. -/
theorem stage_query (init : Initial saved initial)
    (found : Found s (addr lc_) (addr rc_) oldL oldR)
    (mem : Direct.Junction.Memory s.heap loc tab xs)
    (leftAt : Anchored s.heap (addr lc_) xs oldL) (rightAt : Anchored s.heap (addr rc_) xs oldR) :
    ∃t ix spent n fee peak,Stage ys_ s t fee peak n ∧
      Driver.Resident t.heap s.heap.keys ys_ (addr lc_) lc_ rc_ saved.saved ix spent ∧
      peak≤s.size+4*saved.saved.rows.size+1 ∧ t.size≤peak ∧
      fee+1000*Ordinary.credit ix spent (numericToken saved.saved)≤
        103000*saved.saved.rows.size+20000000*initial+4029 ∧
      ∀(u : Mem),Driver.SweepFrame s.heap.keys t.heap u.heap (addr lc_) →
        CellAt u.heap xs addr (u.reg 60) cellL_ cellR_ tip (u.reg 134) →
        Direct.Junction.Memory u.heap loc tab xs → u.reg 5=.nil → u.reg 19=.scalar 0 →
        ∀{sound width} {step : Historical.Step win_ (.forward lc_ rc_ saved sound width) cellL_ cellR_ bands},
        Historical.CellCost win_ step expense events →
        ∃w k due,revisit.Runs u w (1000*k+40) u.size ∧ w.heap=u.heap ∧
          Response u.heap loc ys_ ix saved.saved a₁ b₁ bands w k due ∧
          fee+(1000*k+40)+due≤103000*saved.saved.rows.size+20000000*(initial+expense.rounds)+4069 := by
  obtain ⟨t,out,b,n,fee,peak,k,run,_,_,res,_,_,cost,vol,live⟩ :=
    make_stage init found mem leftAt rightAt
  refine ⟨t,out,b,n,fee,peak,run,res,vol,live,cost,?_⟩
  intro u frame cell source nil_ zero sound width step paid
  obtain ⟨w,k,due,go,heap,_,_,ans,bill⟩ :=
    cell.run_resident source nil_ zero (res.through frame) paid
  exact ⟨w,k,due,go,heap,ans,by omega⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
