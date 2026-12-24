module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSetup
import Mathlib.Tactic

/-! Obtain both physical search budgets from the forward and reverse traces of the same creation. -/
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


open Direct Exchange Seeding EqualityIndex.Pivot.Shared.Incremental
variable {I : Inputs} {d : Bool} {builder : Direct.Builder I d} {model : Direct.Model I d X}

def Funded (v : Direct.Model I d X) :=
  ∃n,SeedQueue v.table (inside v.arc.main) n ∧ n≤202*(1+I.left.length+I.right.length)

/-- The node and sample writer runs on the actual source heap. It may
have been relocated or extended since the initial certificate trace. -/
theorem Funded.install (funds : Funded model) (ok : model.Valid)
    {where_ : SiteEnd X (I.side d).toFinset model.G → ℕ}
    (v : Linked h xs where_ (model.arc.low::model.arc.main.records))
    (source : Direct.Junction.Memory h loc model.table xs) :
    Installed h loc xs where_ model.arc.main
      (4041236000*(1+I.left.length+I.right.length)) (48*(I.left.length+I.right.length)+3) := by
  obtain ⟨_,queue,time⟩ := funds
  have bound := ok.volume
  unfold ArchiveSpace.volume at bound
  exact (v.setup source queue).mono (by omega) (by omega)

theorem first_funds (exec : builder.Runs) (ok : builder.Checked) : Funded builder.model := by
  obtain ⟨n,queue,charge⟩ := boot_queue exec.geometric.first.traces
  rw [←builder.arc.view.retained] at queue
  have count : 1+(I.side (!d)).length+(I.side d).length=1+I.left.length+I.right.length := by
    cases d
    · change 1+I.right.length+I.left.length=_
      omega
    · rfl
  have budget := ok.initial.correct.first.cost
  rw [count] at budget
  unfold Seeding.Directional.work at budget
  exact ⟨_,queue,by omega⟩

theorem both_funded (exec : builder.Runs) (ok : builder.Checked) :
    ∃z,Model.Turn I d builder.model z 16 ∧ Funded builder.model ∧ Funded z ∧ z.Valid := by
  obtain ⟨l,r,m,u,sw⟩ := ok.valid.ready.turn
  let a : Direct.Archive builder.model.other builder.model.table builder.model.K builder.model.G := ⟨l,r,m,u⟩
  let z : Model I (!d) (I.side d).toFinset :=
    ⟨builder.model.source,builder.model.other,builder.model.table,builder.model.K,builder.model.G,a,builder.model.fixed,builder.model.moving,
     builder.model.links,builder.model.pins.exchange,builder.model.markers,builder.model.cache.turn⟩
  have run : Model.Turn I d builder.model z 16 := .roots builder.model a sw
  have valid := (run.correct ok.valid).1
  have call := exec.geometric.second.traces
  obtain ⟨n,queue,charge⟩ := boot_queue call
  have slots : inside z.arc.main=Seeding.records builder.arc.plan.right.pieces := by
    change inside m=_
    rw [sw.forward]
    change (outside builder.arc.view.back).map Exchange.Record.active=_
    rw [builder.arc.view.held,call.original]
  rw [←slots] at queue
  have count : 1+(I.side d).length+(I.side (!d)).length=1+I.left.length+I.right.length := by
    cases d
    · rfl
    · change 1+I.right.length+I.left.length=_
      omega
  have budget := ok.initial.correct.second.cost
  rw [count] at budget
  unfold Seeding.Directional.work at budget
  exact ⟨z,run,first_funds exec ok,⟨_,queue,by omega⟩,valid⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
