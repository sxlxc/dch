module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RememberThree
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardCapture
import Mathlib.Tactic

/-! The old owner transition pointers remain available after the guard walk. -/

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
set_option maxRecDepth 5796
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

open GuardRegister

/-- Record both walk destinations before the old shortcut rows are scrubbed.
The journal cells 1 to 6 are no longer needed by the undo routine. -/
def rememberComplete {P : Invariant}
    (chords : ∀ {x I K}, P.holds x I K → historical.holds x I K) (M : ℕ) :
    Observer P (carry (extraSpace M)) where
  time := (rememberThree chords M).time + 1 + (2*6+1+579)
  early f := (rememberThree chords M).early f
  read f := Routine.seq (Fin.castAdd _ (Start.editArg 19)) ((rememberThree chords M).read f)
    (Observer.prepare ((cells.trans (tap (cutSpace M))).trans f) GuardRegister.feed (Start.editArg 19) Cursor.outward)
  saved job r := (rememberGuard chords M).saved job r ∧ Ticket.Captured job (r ∘ captionBank M)
  runs := by
    intro R inj root I J K G u b flip p xs h g src out D k s st job ready edit built sp ptr front v
    obtain ⟨m,z,n,t,before,check,tm,keep,log⟩ :=
      (rememberThree chords M).runs inj ready edit built sp ptr front v
    obtain ⟨w,go,seen⟩ := GuardRegister.run job
    rw [←front] at go
    let dest := (cells.trans (tap (cutSpace M))).trans inj
    let last := RegisterMap.words dest z w
    have extra := Observer.prepare_runs dest (Start.editArg 19) (GuardRegister.input (job:=job) front) go z
    have combined := Routine.seq_runs (Fin.castAdd R (Start.editArg 19)) check extra
    refine ⟨m,last,n,_,before,combined.mono le_rfl (max_le le_rfl le_rfl),by omega,?_,⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro j
      exact (RegisterMap.outside dest z w (fun i h =>
        CutUndo.tap_off _ (cells i) j (inj.injective h))).trans (keep j)
    · apply GuardRegister.saved log.1.1
      intro j off
      exact RegisterMap.outside dest z w (fun i h =>
        off i ((tap _).injective (inj.injective h)))
    · have eq : (last ∘ inj) ∘ arcBank M = (z ∘ inj) ∘ arcBank M := by
        funext j
        exact RegisterMap.outside dest z w (fun i h => logs_clear (cells i) j (inj.injective h))
      rw [eq]
      exact log.1.2
    · intro state a
      exact ⟨(RegisterMap.inside dest z w 1).trans (seen a).1,
        (RegisterMap.inside dest z w 2).trans (seen a).2⟩
    have eq : (last ∘ inj) ∘ captionBank M = (z ∘ inj) ∘ captionBank M := by
      funext j
      exact RegisterMap.outside dest z w (fun i h => caption_cut (cells i) j (inj.injective h))
    rw [eq]
    exact log.2

end Block


end DCH.Unified.Merger.PhysMergerFinal.Finish
