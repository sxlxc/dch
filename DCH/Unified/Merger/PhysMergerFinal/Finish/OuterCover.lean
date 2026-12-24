module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterSnapshot
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IncidentColumn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open SpineCore.Init SpineCore.Init.Cross OwnerPatch
open TieBookWrapper (Row)
variable {o v : OwnerRec} {base placed : Heap} {tab : IncidentTable}

open Set

def Fills (_q : Routed r y events div initial final s a elapsed work)
    (x : Data) (sites : List SiteData) :=
  ∀ᶠ t in levels, ∃ first : First a (middle r) elapsed t,
    Nonempty (Passage first s y events div initial final work) ∧
    ∀ p ∈ Icc (Reverse.history first).repaired.lo (Reverse.history first).repaired.hi,
      ∃ z ∈ sites, p ∈ Icc ((Axis.columns t (painted t J G) x).lo z)
        ((Axis.columns t (painted t J G) x).hi z)

variable {cols : Columns} {A' : Inputs} {d : Bool} {z : SiteData}

theorem hit_site (live : LiveGraph x root base placed tab) (logic : BareLogical x J G name)
    (model : Model τ A' J x cols) (mo : o ∈ owners x) {w : Joint A' d}
    (desc : Describes τ o d w) (mz : z ∈ spine x)
    (hit : w.e.point.1 ∈ Icc (cols.lo z) (cols.hi z)) :
    ∃ high, Cross.target tab high z = some o.addr := by
  rcases hit.1.eq_or_lt with low|l
  · exact ⟨false,(slot_iff live logic mz mo false).mpr ((right_match live model mz mo desc).mpr low)⟩
  rcases hit.2.eq_or_lt with high|u
  · exact ⟨true,(slot_iff live logic mz mo true).mpr ((left_match live model mz mo desc).mpr high.symm)⟩
  have lt := model.band mz rfl _ ⟨l,u⟩
  have eq := w.common
  cases b : z.polarity <;> rw [b] at lt <;> cases d
  · exact (lt.ne eq).elim
  · exact (lt.ne eq.symm).elim
  · exact (lt.ne eq.symm).elim
  exact (lt.ne eq).elim

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
