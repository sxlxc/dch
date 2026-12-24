module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineAccess
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetPins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveDossier
import Mathlib.Tactic

/-! Evidence used to probe the two boundary descriptors for each scheduled gap. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore SpineCore.Init Overlay
variable {J : Inputs} {G : Finset Point} {name : TieBookWrapper.Name} {tab : IncidentTable}
  {outer : Heap} {zz : SiteData}

structure Supplied (J : Inputs) (G : Finset Point) (name : TieBookWrapper.Name)
    (root : ℕ) (x : Data) (h : Heap) : Prop where
  graph : ∃ base outer tab, LiveGraph x root base outer tab ∧ SpineOverlay x outer h
  top : h.lookup root = some (headerRow x)
  logic : BareLogical x J G name
  geo : ∀ᶠ τ in levels, Geometry τ (painted τ J G) x h (Axis.columns τ (painted τ J G) x)
  ordinary : ArchiveNames.Ordinary x
  crossings : ArchiveNames.Crossings x
  tags : TaggedCuts x
  tips : ∀ d, SpineFront.HistoricalTips x J G d

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
