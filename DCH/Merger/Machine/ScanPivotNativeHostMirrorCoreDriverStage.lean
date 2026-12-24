module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverThrough
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamLoad
import Mathlib.Tactic

/-! Use the two station backlinks to pay for the selected cell without an extra search for its source interval. -/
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

/-- The two station pointers and the rays just found by the certificate
sweep are live at this point. No endpoints of the source interval are
supplied. -/
structure Found (s : Mem) (i j : ℕ) (a b : old_) : Prop where
  left : s.reg 136=.ptr i
  right : s.reg 135=.ptr j
  low : exitSample s.heap (s.reg 148) (some a.right)
  high : exitSample s.heap (s.reg 149) (some b.left)
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0

inductive Stage (xs : List ℕ) : Mem → Mem → ℕ → ℕ → ℕ → Prop
  | read {s a t : Mem} {fee peak rounds}
      (pull : (fingers.code 5).Runs s a 5 s.size)
      (run : Driver.Build xs a t fee peak rounds) :
      Stage xs s t (5+fee) (max s.size peak) rounds

theorem make_stage (init : Initial saved initial) (found : Found s i j oldL oldR)
    (mem : Direct.Junction.Memory s.heap loc tab xs)
    (leftAt : Anchored s.heap i xs oldL) (rightAt : Anchored s.heap j xs oldR) :
    ∃t ix spent n fee peak k,Stage ys_ s t fee peak n ∧
      Physical.Extends s.heap k ∧ Driver.Placed k t.heap i ∧
      Driver.Resident t.heap s.heap.keys ys_ i lc_ rc_ saved.saved ix spent ∧
      Ordinary.Start k loc ys_ saved (.ordinary ix) n (Ordinary.credit ix spent (numericToken saved.saved)) ∧
      (∀j : Reg,j.val<132 → t.reg j=s.reg j) ∧
      fee+1000*Ordinary.credit ix spent (numericToken saved.saved)≤
        103000*saved.saved.rows.size+20000000*initial+4029 ∧
      peak≤s.size+4*saved.saved.rows.size+1 ∧ t.size≤peak := by
  have win := mem.slice (sl:=saved.saved.rows) saved.frame.backing
  obtain ⟨l,r⟩ := tips mem leftAt rightAt saved.valid.1 saved.valid.2.1.1.le saved.frame.backing
  have hand : Guards s s i j (some oldL.right) (some oldR.left) :=
    ⟨rfl,fun _ _ => rfl,found.left,found.right,found.low,found.high⟩
  obtain ⟨a,read_,prep⟩ := fingers_exec hand found.nil_ found.zero l r
  obtain ⟨_,_,live⟩ := l
  have size : a.size=s.size := congrArg (fun h => h.keys.card) prep.heap
  obtain ⟨t,out,n,u,fee,peak,k,go,ex,ch,home,start,safe_,cost,vol,space⟩ :=
    Driver.build_selected (s:=a) (prep.heap ▸ win) init prep.args prep.left
      (prep.heap ▸ Retained.read_live live)
  rw [prep.heap] at ex home
  rw [size] at space
  have eq : (ys_).length=saved.saved.rows.size := win.length
  refine ⟨t,out,u,n,_,_,k,.read (fingers.sound 5 read_).1 go,ex,ch,home,start,?_,by omega,by omega,by omega⟩
  intro reg small
  refine (safe_ _ small).trans (prep.regs _ ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨by rintro rfl;revert small;decide,by rintro rfl;revert small;decide,
    by rintro rfl;revert small;decide,by rintro rfl;revert small;decide,by rintro rfl;revert small;decide,
    by rintro rfl;revert small;decide,by rintro rfl;revert small;decide⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
