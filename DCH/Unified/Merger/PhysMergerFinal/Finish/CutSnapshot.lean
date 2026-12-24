module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ObserverBank
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoCapture
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublishProgram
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

namespace CutUndo
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
open Block (area)
def origins (i : Fin 80) : Source TableWidth :=
  match i.val with
  | 1 => .copy (Start.editArg 1)
  | 2 => .copy (Start.editArg 126)
  | 3 => .copy (Start.editArg 131)
  | 4 => .copy (Start.editArg 132)
  | 5 => .copy (Start.editArg 133)
  | 6 => .copy (Start.editArg 119)
  | _ => .clear

theorem original {x : TableMem} (e : frontSnapshot x = job.t) :
    Load x origins (inputs job) := by
  intro i
  rw [inputs,←e]
  unfold origins feed
  generalize i.val = n
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

def tap (e : Fin 80 ↪ Fin N) : Fin 80 ↪ Fin (depth (area (3+N))) :=
  (e.trans (Banks.right 3 N)).trans (Function.Embedding.trans ((Banks.right Block.scratchWidth (3+N)).trans (Banks.right 16 _))
    (Banks.right (R_win+R_tp) _))

theorem tap_off (e : Fin 80 ↪ Fin N) (i : Fin 80) (j : Fin 3) :
    tap e i ≠ carry N j := by
  intro eq
  have bad := congrArg Fin.val eq
  change R_win+R_tp + (16 + (Block.scratchWidth + (3+(e i).val))) =
    R_win+R_tp + (16 + (Block.scratchWidth + j.val)) at bad
  omega

def observer (e : Fin 80 ↪ Fin N) : Observer historical (carry N) where
  time := 1+(2*80+1+captureCost)
  early _ := .skip _ _
  read f := Observer.prepare ((tap e).trans f) origins (Start.editArg 19) capture
  saved job r := Saved job (r ∘ tap e)
  runs := by
    intro R inj root I J K G u b flip p xs h g src out D k s st job ready edit built _ _ front v
    obtain ⟨⟨r,f⟩,go,hp,got⟩ := capture_runs built edit (ready.1.2.2 b)
    change f = job.t.heap at hp
    subst f
    have load := original (job:=job) front
    rw [←front] at go
    let dest := (tap e).trans inj
    refine ⟨v,_,_,_,Routine.skip_runs _,Observer.prepare_runs dest (Start.editArg 19) load go v,le_rfl,?_,?_⟩
    · intro j
      exact RegisterMap.outside _ _ _ (fun i eq => tap_off e i j (inj.injective eq))
    have eq : (RegisterMap.words dest v r ∘ inj) ∘ tap e = r :=
      funext fun i => RegisterMap.inside dest v r i
    rw [eq]
    exact got

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish
