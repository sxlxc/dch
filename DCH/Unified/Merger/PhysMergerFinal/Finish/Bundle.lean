module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Outputs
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
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

abbrev WindowSize := Wide+16+3
abbrev Packet := Fin WindowSize → Word

theorem pair_off {m n w : ℕ} {l : Fin m ↪ Fin w} {r : Fin n ↪ Fin w}
    (sep : ∀ i j, l i ≠ r j) (k : Fin w) (a : ∀ i, l i ≠ k) (b : ∀ i, r i ≠ k) :
    ∀ i, Dock.pair l r sep i ≠ k := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Dock.pair,a,b]

theorem strong (N : ℕ) (i : Fin Wide) (j : Fin 16) : kit N i ≠ Ends.lane (scratchWidth+N) j :=
  kit_away N _ (scan_free N j) i

def main (N : ℕ) := Dock.pair (kit N) (Ends.lane (scratchWidth+N)) (strong N)

def afterKit (N : ℕ) : Fin N ↪ Fin (count N) :=
  ((Banks.right scratchWidth N).trans (Banks.right 16 _)).trans (spareMap _)

theorem main_disjoint (N : ℕ) (i : Fin (Wide+16)) (j : Fin N) :
    main N i ≠ afterKit N j := by
  refine pair_off _ _ (kit_away N _ (later_free N j)) ?_ i
  intro k h
  have bad := congrArg Fin.val ((spareMap _).injective h)
  change k.val = 16 + (scratchWidth + j.val) at bad
  omega

def memoAt (N : ℕ) : Fin 3 ↪ Fin (count (3+N)) :=
  (Fin.castAddEmb N).trans (afterKit (3+N))

theorem right_disjoint (N : ℕ) (i : Fin (Wide+16)) (j : Fin 3) :
    main (3+N) i ≠ memoAt N j := main_disjoint _ i (Fin.castAdd N j)

def bundle (N : ℕ) := Dock.pair (main (3+N)) (memoAt N) (right_disjoint N)

def spare (N : ℕ) : Fin N ↪ Fin (count (3+N)) :=
  (Banks.right 3 N).trans (afterKit (3+N))

theorem free_space (N : ℕ) (i : Fin WindowSize) (j : Fin N) :
    bundle N i ≠ spare N j := by
  refine pair_off _ _ (fun k => main_disjoint _ k (Fin.natAdd 3 j)) ?_ i
  intro k h
  have bad := congrArg Fin.val ((afterKit _).injective h)
  change k.val = 3 + j.val at bad
  omega

def dataIx (i : Fin Wide) : Fin WindowSize := Fin.castAdd 3 (Fin.castAdd 16 i)
def scanIx (i : Fin 16) : Fin WindowSize := Fin.castAdd 3 (Fin.natAdd Wide i)
def hullIx (i : Fin 3) : Fin WindowSize := Fin.natAdd (Wide+16) i
def argIx (i : Fin 140) : Fin WindowSize := dataIx (below (old (SpineFront.arg i)))
def mainIx (i : Fin R_tp) : Fin WindowSize := dataIx (below (postBank i))

theorem leftPart {m n w : ℕ} (l : Fin m ↪ Fin w) (r : Fin n ↪ Fin w)
    (sep : ∀ i j, l i ≠ r j) (i : Fin m) :
    Dock.pair l r sep (Fin.castAdd n i) = l i := by simp [Dock.pair]

theorem rightPart {m n w : ℕ} (l : Fin m ↪ Fin w) (r : Fin n ↪ Fin w)
    (sep : ∀ i j, l i ≠ r j) (j : Fin n) :
    Dock.pair l r sep (Fin.natAdd m j) = r j := by simp [Dock.pair]

theorem dataIx_eq (N : ℕ) (i : Fin Wide) :
    bundle N (dataIx i) = kit (3+N) i := (leftPart _ _ (right_disjoint N) (Fin.castAdd 16 i)).trans
    (leftPart _ _ (strong _) i)

theorem scanIx_eq (N : ℕ) (i : Fin 16) :
    bundle N (scanIx i) = Ends.lane (scratchWidth+(3+N)) i := (leftPart _ _ (right_disjoint N) (Fin.natAdd Wide i)).trans
    (rightPart _ _ (strong _) i)

theorem hullIx_eq (N : ℕ) (i : Fin 3) :
    bundle N (hullIx i) = shelf _ (carry N i) := rightPart _ _ (right_disjoint N) i

namespace Routed
def packet : Packet := q.output.reg ∘ bundle _

theorem oldArg (i : Fin 140) :
    q.packet (argIx i) = job.t.reg (SpineFront.arg i) := by
  rw [packet,Function.comp_apply,argIx,dataIx_eq,kit_below]
  exact congrFun q.keeps.words _

theorem frontReg (i : Fin R_tp) : q.packet (mainIx i) = y.reg i := by
  rw [packet,Function.comp_apply,mainIx,dataIx_eq,kit_below]
  exact congrFun q.keeps.post _

theorem stamp (i : Fin 16) : q.packet (scanIx i) = Ends.markers (feeds q.pass) i := by
  rw [packet,Function.comp_apply,scanIx_eq]
  exact congrFun q.ends _

theorem hullReg (i : Fin 3) : q.packet (hullIx i) = savedHull r i := by
  rw [packet,Function.comp_apply,hullIx_eq]
  exact congrFun q.memory _

end Routed
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
