module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArcRead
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

namespace Block
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
open CutUndo (tap)
variable {M : ℕ}

namespace GuardRegister
def cells : Fin 6 ↪ Fin 80 := ⟨fun j => ⟨j.val+1,by omega⟩,
  by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp at this;exact this⟩

def feed (i : Fin 6) : Source TableWidth :=
  if i = 1 then .copy (Start.editArg 126) else .copy (Start.editArg 127)

def args (job : Work root I J K G u b flip p xs h f src out) (i : Fin 6) : Word :=
  if i = 1 then .ptr job.lo.addr else .ptr job.hi.addr

theorem input {t : TableMem} (eq : frontSnapshot t = job.t) : Load t feed (args job) := by
  intro i
  have l : t.reg (Start.editArg 126) = .ptr job.lo.addr := by
    have h := job.west
    rw [←eq] at h
    exact h
  have r : t.reg (Start.editArg 127) = .ptr job.hi.addr := by
    have h := job.east
    rw [←eq] at h
    exact h
  unfold feed args
  split
  · exact l.symm
  exact r.symm

theorem saved {r v : CutUndo.Regs} (old : CutUndo.Saved job r)
    (keep : ∀ j, (∀ i, cells i ≠ j) → v j = r j) : CutUndo.Saved job v := by
  have slot (j k) : v (CutUndo.slot j k) = r (CutUndo.slot j k) := by
    apply keep
    intro i eq
    have big := CutUndo.big j k
    rw [←eq] at big
    change 8 ≤ i.val + 1 at big
    omega
  have has {j z} (a : CutUndo.Has r j z) : CutUndo.Has v j z := by
    exact ⟨(slot ..).trans a.1,fun high => (slot ..).trans (a.2 high)⟩
  refine ⟨(keep 0 (by decide)).trans old.nil,(keep 7 (by decide)).trans old.gate,old.test,?_,?_⟩
  · intro j mj
    rcases old.data.source j mj with nil|⟨z,mz,a⟩
    · exact .inl fun high => (slot ..).trans (nil high)
    exact .inr ⟨z,mz,has a⟩
  intro z mz
  obtain ⟨j,mj,a⟩ := old.data.covers z mz
  exact ⟨j,mj,has a⟩

def West (job : Work root I J K G u b flip p xs h f src out) (r : CutUndo.Regs) :=
  ∀ {state : CursorMem} (a : Enclosed job state),
    r (cells 1) = .ptr a.left.addr ∧ r (cells 2) = .ptr a.right.addr

end GuardRegister

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
