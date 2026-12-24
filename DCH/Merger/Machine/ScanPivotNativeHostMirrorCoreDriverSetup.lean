module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSamples
public import DCH.Merger.Machine.ScanPivotDynamicCreate
import Mathlib.Tactic

/-! Allocate the temporary headers and all persistent records from the directional selection stream. -/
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

theorem PassFrame.before {a : Storage} (g : Grows a h) (v : PassFrame addr batch h k) :
    PassFrame addr batch a k :=
  ⟨g.1.trans v.keep,fun b i inc off =>
    (Driver.SweepFrame.extend (extension g)).trans (v.safe b i inc off),
    fun free mem => v.source free (memory_grows mem g),
    fun i f a b w r => v.fields i f a b w (g.read r)⟩

/-- The temporary stream includes exactly one four-field cell per
header. Its allocation, traversal and release are charged here. -/
inductive SetUp : Storage → List (ℕ × Option Overlay.Selected) → Storage → ℕ → ℕ → Prop
  | run {h k j xs entries t u peak}
      (write : Package h xs j entries t) (put : Fill j entries k u peak) :
    SetUp h xs k (t+u+4*xs.length+2) (peak+xs.length)

def Installed (h : Storage) (loc : Point→ℕ) (xs : List ℕ) (addr : prior_→ℕ)
    {tab : CandidateTable X} {p q : prior_} (sites : Sites tab p q)
    (work space : ℕ) :=
  ∃k fee peak remaining,SetUp h ((p::sites.records).map (selection addr)) k fee peak ∧
    PassFrame addr (p::sites.records) h k ∧ Direct.Junction.Memory k loc tab xs ∧
    Durable h.keys k xs addr tab sites remaining ∧
    fee+remaining≤work ∧ k.keys.card≤peak ∧ peak≤h.keys.card+space

theorem Linked.setup (v : Linked h xs addr (l::sites.records))
    (mem : Direct.Junction.Memory h loc tab xs)
    (init : SeedQueue tab (Exchange.inside sites) seed) :
    Installed h loc xs addr sites
      (103000*ArchiveSpace.forwardRows sites+20000000*seed+4111*sites.records.length+74)
      (4*ArchiveSpace.forwardRows sites+4*sites.records.length+3) := by
  obtain ⟨j,ports,a,run,g,supply,time,rows⟩ := v.package
  obtain ⟨k,b,peak,left,fill,fr,after,book,bill,live,size⟩ :=
    provision (memory_grows mem g) supply init
  refine ⟨k,_,_,_,.run run fill,fr.before g,after,book.shrink g.1,?_,?_,?_⟩ <;>
    simp only [List.length_map,List.length_cons] at * <;> omega

theorem Installed.mono {a b c d : ℕ} (v : Installed h loc xs addr sites a b)
    (time : a≤c) (size : b≤d) : Installed h loc xs addr sites c d := by
  obtain ⟨k,t,r,u,run,fr,out,book,bill,live,space⟩ := v
  exact ⟨_,_,_,_,run,fr,out,book,bill.trans time,live,by omega⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
