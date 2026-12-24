module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSweep
import Mathlib.Tactic

/-! Materialize both exit samples of each ordinary selection as part of creation. -/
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

/-- The record emitted by the initial selection algorithm contains the
two exits in ordinary point coordinates. Pass their components and
unit scale to the same sample writer used during repair. -/
def selection (addr : prior_→ℕ) : prior_ → ℕ × Option Overlay.Selected
  | .selected c => (addr (.selected c),some (Overlay.Selected.ofCertificate c))
  | .equality e => (addr (.equality e),none)

def component (h : Storage) (p : Point) : Mem :=
  ⟨fun j => if j=159 then .scalar p.1 else if j=160 then .scalar p.2 else
    if j=161 then .scalar 1 else .nil,h⟩

theorem component_save (h : Storage) (p : Point) :
    ∃t,save.Runs (component h p) t 25 (h.keys.card+1) ∧
      Grows h t.heap ∧ t.size=h.keys.card+1 ∧ exitSample t.heap (t.reg 149) (some p) := by
  have arg : Output (component h p) p 159 160 161 :=
    ⟨⟨p.1,p.2,1⟩,⟨zero_lt_one,(mul_one _).symm,(mul_one _).symm⟩,rfl,rfl,rfl⟩
  obtain ⟨t,run,fr,size,_,value⟩ := save_runs _ arg
  exact ⟨t,run,fr.growth,size,value⟩

/-- One pass, one header per guard. Include the two sample allocations,
the argument moves, the branch and the header emission. -/
inductive Package : Storage → List (ℕ × Option Overlay.Selected) → Storage → List Entry → ℕ → Prop
  | nil (h : Storage) : Package h [] h [] 1
  | boundary {h k xs ys work} (i : ℕ) (tail : Package h xs k ys work) :
      Package h ((i,none)::xs) k (⟨i,true,.nil,.nil⟩::ys) (work+8)
  | pair {h k xs ys work} (i : ℕ) (d : Overlay.Selected) {a b : Mem}
      (red : save.Runs (component h d.right) a 25 (h.keys.card+1))
      (blue : save.Runs (component a.heap d.left) b 25 (a.size+1))
      (tail : Package b.heap xs k ys work) :
      Package h ((i,some d)::xs) k (⟨i,false,a.reg 149,b.reg 149⟩::ys) (work+66)

structure Linked (h : Storage) (xs : List ℕ) (addr : prior_→ℕ) (batch : List prior_) : Prop where
  unique : (batch.map addr).Nodup
  clear : ∀u∈batch,addr u∉xs
  known : ∀c : old_,.selected c∈batch → Anchored h (addr (.selected c)) xs c

theorem Linked.shorten (v : Linked h xs addr (l::batch)) (g : Grows h k) : Linked k xs addr batch :=
  ⟨(List.nodup_cons.mp v.unique).2,fun u m => v.clear u (List.mem_cons_of_mem _ m),
    fun c m => (v.known c (List.mem_cons_of_mem _ m)).grows g⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
