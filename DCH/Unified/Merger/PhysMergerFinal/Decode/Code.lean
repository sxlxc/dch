module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedSweep
import Mathlib.Tactic

/-! Read the turn records in reverse chronological order. Field 1 is
the link for all three cases. A selected pivot needs one zeroed marker. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}

def marker (w : Word) : Row := ![.nil,w,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

inductive Op
  | pause (z : SiteData) (p : Word)
  | select (i : ℕ)
  | invert (d : BandJob)

def Op.addr : Op → ℕ
  | .pause z _ => z.addr
  | .select i => i
  | .invert d => d.addr

def Op.row : Op → Word → Row
  | .pause z p, w => siteRow z p w
  | .select _, w => marker w
  | .invert d, w => d.raw w

def Op.parked : Op → Option SiteData
  | .pause z _ => some z
  | _ => none

def Op.spare : Op → Option ℕ
  | .select i => some i
  | _ => none

def top : List Op → Word → Word
  | [], w => w
  | o :: _, _ => .ptr o.addr

def Reads (g : Heap) (w : Word) : List Op → Prop
  | [] => True
  | o :: os => g.lookup o.addr = some (o.row (top os w)) ∧ Reads g w os

theorem Reads.mono {os : List Op} (read : Reads g p os) (keep : CertRefine.Seed.Contains g f) :
    Reads f p os := by
  induction os with
  | nil => trivial
  | cons o os ih => exact ⟨keep _ _ read.1,ih read.2⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
