module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverContinuity
import Mathlib.Tactic

/-! Budget the header traversal and the future query reserve on the very heap returned by the sweep. -/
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

/-- Credit is measured in the same units as the machine reload and query.
Space includes the one-row restart records. -/
def Provisioned (h : Storage) (loc : Point→ℕ) (xs : List ℕ)
    (addr : prior_→ℕ) (rays : prior_→Word × Word)
    {tab : CandidateTable X} {p q : prior_} (sites : Sites tab p q) (seed : ℕ) :=
  ∃k fee peak remaining,Fill h ((p::sites.records).map (entry addr rays)) k fee peak ∧
    PassFrame addr (p::sites.records) h k ∧ Direct.Junction.Memory k loc tab xs ∧
    Durable h.keys k xs addr tab sites remaining ∧
    fee+remaining≤103000*ArchiveSpace.forwardRows sites+20000000*seed+4041*sites.records.length+1 ∧
    k.keys.card≤peak ∧ peak≤h.keys.card+4*ArchiveSpace.forwardRows sites+sites.records.length

variable {tail : Sites tab m n}

theorem Provisioned.skip {cell : Historical.Cell tab l m} {a : ℕ}
    (rest : Provisioned h loc xs addr rays tail seed)
    (border : (Historical.signal l).crossing=true ∨ (Historical.signal m).crossing=true) :
    Provisioned h loc xs addr rays (.step cell tail) (a+seed) := by
  obtain ⟨_,_,_,_,go,fr,mem,book,time,live,peak⟩ := rest
  unfold Provisioned
  simp only [Sites.records,List.map_cons,List.length_cons,ArchiveSpace.forwardRows]
  exact ⟨_,_,_,_,.skip border go,fr.skip,mem,(fun k post => .skip border (book k (fun c m => post c (.tail _ m)))),by omega,live,by omega⟩

variable {later : Sites tab (.selected oldR) n} {cost_ : ℕ}

theorem Provisioned.selected {sound width}
    (mem : Direct.Junction.Memory h loc tab xs)
    (supply : Supply h xs addr rays (lc_::rc_::later.records))
    (first : Initial saved cost_)
    (rest : ∀k,Supply k xs addr rays (rc_::later.records) → Direct.Junction.Memory k loc tab xs →
      Provisioned k loc xs addr rays later seed) :
    Provisioned h loc xs addr rays (.step (.forward lc_ rc_ saved sound width) later) (cost_+seed) := by
  obtain ⟨t,out,b,n_,fee,peak,k,run,ex,ch,res,_,_,cost,vol,live⟩ :=
    make_stage first supply.ports mem (supply.given _ List.mem_cons_self).1
      (supply.tail.given _ List.mem_cons_self).1
  change Physical.Extends h k at ex
  change Driver.Resident t.heap h.keys _ _ _ _ _ _ _ at res
  obtain ⟨ready,valid⟩ := supply.progresses mem ex ch
  obtain ⟨j,work,space,after,go,fr,final_,stock,time,last,rows⟩ := rest t.heap ready valid
  have past := res.through (fr.safe h.keys _ supply.tail.live (List.nodup_cons.mp supply.unique).1)
  change peak≤h.keys.card+4*saved.saved.rows.size+1 at vol
  change t.heap.keys.card≤peak at live
  have size : ArchiveSpace.storedRows saved.cell=saved.saved.rows.size := rfl
  unfold Provisioned
  simp only [Sites.records,List.map_cons,List.length_cons,ArchiveSpace.forwardRows,ArchiveSpace.rows,size]
  obtain ⟨a,_,link,_⟩ := (supply.given _ List.mem_cons_self).1
  have kept := stock.shrink (ex.keys.trans ch.keep)
  exact ⟨j,_,_,_,.put ⟨rfl,rfl⟩ run go,.prepend ex ⟨a,link⟩ ch fr,final_,
    (fun k post => .save (past.through (post _ List.mem_cons_self))
      (kept k (fun c m => post c (.tail _ m)))),by omega,
    last.trans (le_max_right _ _),by omega⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
