module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CaptionBank
import Mathlib.Tactic

/-! Keep the source, contact and separator journals in disjoint observer registers. -/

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

def rememberThree {P : Invariant}
    (chords : ∀ {x I K}, P.holds x I K → historical.holds x I K) (M : ℕ) :
    Observer P (carry (extraSpace M)) where
  time := (2*64+1+500)+1+(2*32+1+200)+1+(2*80+1+CutUndo.captureCost)
  early f := Routine.seq (Fin.castAdd _ (Start.editArg 19))
    (Observer.prepare ((captionBank M).trans f) captionFeed (Start.editArg 19) Ticket.captureMore)
    (Observer.prepare ((arcBank M).trans f) arcFeed (Start.editArg 19) Cost.capture)
  read f := Observer.prepare ((tap (cutSpace M)).trans f)
    CutUndo.origins (Start.editArg 19) CutUndo.capture
  saved job r := (rememberBoth chords M).saved job r ∧ Ticket.Captured job (r ∘ captionBank M)
  runs := by
    intro R inj root I J K G u b flip p xs h g src out D k s st job ready edit built sp ptr front v
    obtain ⟨words,scan,caption⟩ := sample_caption sp ptr job
    let augment := (captionBank M).trans inj
    let v' := RegisterMap.words augment v words
    have open_ : Load s captionFeed (fun _ => s.reg (Start.editArg 0)) := fun _ => rfl
    have pre := Observer.prepare_runs augment (Start.editArg 19) open_ scan v
    obtain ⟨r₀,first,records⟩ := sample sp ptr job
    obtain ⟨⟨r,f⟩,go,hp,got⟩ := CutUndo.capture_runs built edit ((chords ready.1).2.2 b)
    change f = job.t.heap at hp
    subst f
    have load := CutUndo.original (job:=job) front
    rw [←front] at go
    let prev := (arcBank M).trans inj
    let dest := (tap (cutSpace M)).trans inj
    let mid := RegisterMap.words prev v' r₀
    have feed : Load s arcFeed (fun _ => s.reg (Start.editArg 0)) := fun _ => rfl
    have begin_ := Routine.seq_runs (Fin.castAdd R (Start.editArg 19)) pre
      (Observer.prepare_runs prev (Start.editArg 19) feed first v')
    refine ⟨mid,_,_,_,begin_.mono le_rfl (max_le le_rfl le_rfl),
      Observer.prepare_runs dest (Start.editArg 19) load go mid,le_rfl,?_,⟨?_,?_⟩,?_⟩
    · intro j
      exact (RegisterMap.outside _ _ _ (fun i eq =>
        CutUndo.tap_off _ i j (inj.injective eq))).trans
          ((RegisterMap.outside prev v' r₀ (fun i eq => arcs_clear i j (inj.injective eq))).trans
            (RegisterMap.outside augment v words (fun i eq => captions_clear i j (inj.injective eq))))
    · have eq : (RegisterMap.words dest mid r ∘ inj) ∘ tap (cutSpace M) = r :=
        funext fun i => RegisterMap.inside dest mid r i
      rw [eq]
      exact got
    · have eq : (RegisterMap.words dest mid r ∘ inj) ∘ arcBank M = r₀ := by
        funext j
        exact (RegisterMap.outside _ _ _ (fun i eq => logs_clear i j (inj.injective eq))).trans
          (RegisterMap.inside prev v' r₀ j)
      rw [eq]
      exact records
    have eq : (RegisterMap.words dest mid r ∘ inj) ∘ captionBank M = words := by
      funext j
      exact (RegisterMap.outside dest mid r (fun i eq => caption_cut i j (inj.injective eq))).trans
        ((RegisterMap.outside prev v' r₀ (fun i eq => caption_arc i j (inj.injective eq))).trans
          (RegisterMap.inside augment v words j))
    rw [eq]
    exact caption

end Block


end DCH.Unified.Merger.PhysMergerFinal.Finish
