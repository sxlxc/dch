module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Dock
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

open Start.Refinement (Whole)
open Mixed.Sweep (Wide)
open RegisterMap (store gather inside)

def spareMap (N : ℕ) : Fin N ↪ Fin (width (Reserve N)) :=
  (Banks.right (R_win+R_tp) N).trans ((Banks.right Slots (depth N)).trans
    ((Banks.right WireToBack.WireToBackWidth (Reserve N)).trans
      (Banks.right Start.Probe.TableWidth (extra (Reserve N)))))

theorem separate_sweep (N : ℕ) (i : Fin (R_tp+(R_win+R_tp))) (j : Fin N) :
    sweepMap N i ≠ spareMap N j := by
  intro e
  have bad := congrArg Fin.val e
  change Whole + R_win + i.val =
    Start.Probe.TableWidth + (WireToBack.WireToBackWidth + (Slots + (R_win + R_tp + j.val))) at bad
  unfold Slots Wide Mixed.Sweep.N at bad
  omega

namespace Ends

def lane (N : ℕ) : Fin 16 ↪ Fin (width (Reserve (16+N))) :=
  (⟨Fin.castAdd N,fun _ _ e => Fin.castAdd_inj.mp e⟩ : Fin 16 ↪ Fin (16+N)).trans (spareMap (16+N))

def send (i : Fin 16) := (start i).map Heads.register

def program (N : ℕ) := Dock.load (sweepMap (16+N)) (lane N)
  (fun i j => separate_sweep _ i (Fin.castAdd N j)) (Refine.main (port 8)) send scan

def price := Dock.cost (Refine.main (port 8)) send + 1

def updated (r : Finish.State (Reserve (16+N))) (y : DisjointCoreTwoPhase.State)
    (v : Refine.Scratch) (g : Fin 3 → List ℕ) :=
  store (lane N) (returnFrom r y v).reg ⟨markers g,y.heap⟩

theorem program_runs (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (pass : Passage first s y events div initial final work)
    (r : Finish.State (Reserve (16+N))) :
    (program N).Runs (returnFrom r y final) (updated r y final (feeds pass))
      (price + steps (feeds pass)) y.size := by
  obtain ⟨_,c,_⟩ := carrier pass
  have empty : (returnFrom r y final).reg (sweepMap _ (Refine.main (port 8))) = .nil :=
    (RegisterMap.inside ..).trans ((Banks.left_reg ..).trans c.nil)
  have send_eq : Dock.data send ((returnFrom r y final).reg ∘ sweepMap _) =
      blank (front ∘ feeds pass) := by
    rw [← hptr pass,← start_eq]
    funext i
    unfold Dock.data send
    rw [BackPrep.Source.value_map]
    have eq : (returnFrom r y final).reg ∘ sweepMap _ ∘ Heads.register = final := by
      funext j
      exact (RegisterMap.inside ..).trans (Banks.right_reg ..)
    rw [Function.comp_assoc,eq]
  have go := scan_runs _ _ (feed_paths edit search geo pass)
  rw [←send_eq] at go
  have run := Dock.load_runs _ (lane N)
    (fun i j => separate_sweep _ i (Fin.castAdd N j)) _ send empty go
  rw [show (returnFrom r y final).size = y.size from rfl,show y.heap.keys.card = y.size from rfl,
    max_self] at run
  exact run
end Ends

end DCH.Unified.Merger.PhysMergerFinal.Finish
