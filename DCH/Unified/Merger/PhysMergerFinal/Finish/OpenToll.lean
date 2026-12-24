module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenChainPorts
import Mathlib.Tactic

/-! Routing costs for copying and clearing the entry registers of the wing programs. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

open BackPrep
namespace Mount
variable {M N : ℕ} {nil_ : Fin M} {send : Fin N → Source M}

theorem cash (xs : List (Step M 10)) (flat : ∀ x ∈ xs, x.cost = 1) :
    (Step.seqList xs).cost = 2*xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := flat x List.mem_cons_self
    specialize ih (fun _ m => flat _ (.tail _ m))
    cases xs with
    | nil => exact one
    | cons y ys =>
      change x.cost + 1 + (Step.seqList (y::ys)).cost = _
      simp only [List.length_cons] at ih ⊢
      omega

theorem toll (nil_ : Fin M) (send : Fin N → Source M)
    (flat : ∀ i, send i = .nil ∨ ∃ k, send i = .copy k) :
    Dock.cost nil_ send = 2*N-1 := by
  unfold Dock.cost routeCost
  rw [cash _]
  · simp [routeList]
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  rcases flat i with eq|⟨_,eq⟩
  · simp [routeStep,eq,Source.instruction,Step.cost]
  simp [routeStep,eq,Source.instruction,Step.cost]

end Mount
end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
