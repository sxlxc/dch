module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Seek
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
namespace Dock
open BackPrep (Source routeRoutine routeCost route_runs)
open RegisterMap (store gather program words inside outside)
variable {m n w : ℕ} (src : Fin m ↪ Fin w) (dst : Fin n ↪ Fin w)
  (apart : ∀ i j, src i ≠ dst j) (nil : Fin m) (send : Fin n → Source m)

def pair (apart : ∀ i j, src i ≠ dst j) : Fin (m+n) ↪ Fin w where
  toFun := Fin.addCases src dst
  inj' := by
    intro i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp only [Fin.addCases_left,Fin.addCases_right]
    · exact fun h => congrArg _ (src.injective h)
    · exact fun h => (apart k l h).elim
    · exact fun h => (apart l k h.symm).elim
    · exact fun h => congrArg _ (dst.injective h)

def fill := program (routeRoutine nil (some ∘ send)) (pair src dst apart)
def cost := routeCost nil (some ∘ send)
def data (r : Fin m → Word) := fun i => (send i).value r

theorem fill_runs (s : Store w 10) (empty : s.reg (src nil) = .nil) :
    (fill src dst apart nil send).Runs s
      (store dst s.reg ⟨data send (s.reg ∘ src),s.heap⟩) (cost nil send) s.size := by
  let a := s.reg ∘ src
  let b := s.reg ∘ dst
  let k := pair src dst apart
  have eq (c : Fin n → Word) :
      store k s.reg (Banks.store a c s.heap) = store dst s.reg ⟨c,s.heap⟩ := by
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext i
    by_cases h : ∃ j, dst j = i
    · obtain ⟨j,rfl⟩ := h
      refine Eq.trans ?_ (inside dst s.reg c j).symm
      have right : k (Fin.natAdd m j) = dst j := by simp [k,pair]
      rw [←right]
      exact (RegisterMap.inside ..).trans (Banks.right_reg ..)
    have ne : ∀ j, dst j ≠ i := fun j e => h ⟨j,e⟩
    refine Eq.trans ?_ (outside dst s.reg c ne).symm
    by_cases g : ∃ j, src j = i
    · obtain ⟨j,rfl⟩ := g
      have left : k (Fin.castAdd n j) = src j := by simp [k,pair]
      exact (congrArg (words k s.reg (Banks.store a c s.heap).reg) left.symm).trans
        ((RegisterMap.inside ..).trans (Banks.left_reg ..))
    apply outside
    intro j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp [k,pair,ne]
    exact fun e => g ⟨l,e⟩
  have go := RegisterMap.runs _ k s.reg (route_runs nil (some ∘ send) a b s.heap empty)
  rw [eq,eq] at go
  have init : store dst s.reg ⟨b,s.heap⟩ = s := RegisterMap.store_gather ..
  rw [init] at go
  exact go

def load (c : Routine n 10) := Routine.seq (src nil)
  (fill src dst apart nil send) (program c dst)

theorem load_runs {s : Store w 10} {t : Store n 10} (empty : s.reg (src nil) = .nil)
    {c : Routine n 10} {time peak : ℕ}
    (run : c.Runs ⟨data send (s.reg ∘ src),s.heap⟩ t time peak) :
    (load src dst apart nil send c).Runs s (store dst s.reg t)
      (cost nil send + 1 + time) (max s.size peak) :=
  Routine.seq_runs (src nil) (fill_runs src dst apart nil send s empty) (RegisterMap.runs _ dst s.reg run)

end Dock

end DCH.Unified.Merger.PhysMergerFinal.Finish
