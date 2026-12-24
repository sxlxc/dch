module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Register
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
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open FingerTree24Mut (Step)
open Start.Probe (TableWidth TableMem)

def Remembered (h : Heap) (i root : ℕ) (v : Fin 3 → Word) : Prop :=
  ∃ a r, h.lookup i = some a ∧ h.lookup root = some r ∧
    v 0 = a 8 ∧ v 1 = a 9 ∧ v 2 = r 8

namespace Remembered
variable {N : ℕ} (save : Fin 3 ↪ Fin N)

def fetch : Step (TableWidth+N) 10 := .seqList [
  .read (Fin.castAdd N (Start.editArg 0)) 8 (Banks.right _ _ (save 0)),
  .read (Fin.castAdd N (Start.editArg 0)) 9 (Banks.right _ _ (save 1)),
  .read (Fin.castAdd N (Start.editArg 9)) 8 (Banks.right _ _ (save 2))]

def program := (fetch save).toRoutine (Fin.castAdd N (Start.editArg 19))

theorem viewRuns {d root I K u k h J G b p xs flip f x} {t : Store (TableWidth+N) 10}
    (rep : AtView d root I K u k h x p) (legal : PerturbedEdit I K b p xs J G flip)
    (split : Split t.heap h f)
    (ptr : t.reg (Fin.castAdd N (Start.editArg 0)) = .ptr (u p))
    (top : t.reg (Fin.castAdd N (Start.editArg 9)) = .ptr root) :
    ∃ g, (program save).Runs t (t.base.extend g) 5 t.size ∧ Remembered h (u p) root (g ∘ save) := by
  obtain ⟨_,est,keys,_⟩ := rep.canonical
  obtain ⟨_,old,_⟩ := est.rep.locator_base _ legal.pivot.1
  have mem : u p ∈ h.keys := keys.symm ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some old)
  obtain ⟨a,read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  obtain ⟨r,key⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (keys.symm ▸ est.rep.root_mem))
  let g := Function.update (Function.update (Function.update t.extra (save 0) (a 8))
      (save 1) (a 9)) (save 2) (r 8)
  have ev : (fetch save).exec (Banks.store t.base.reg t.extra t.heap) =
      some (Banks.store t.base.reg g t.heap) := by
    have addr : t.base.reg (Start.editArg 0) = .ptr (u p) := ptr
    have rootAt : t.base.reg (Start.editArg 9) = .ptr root := top
    have heap (b : Fin N → Word) : (Banks.store t.base.reg b t.heap).heap = t.heap := rfl
    simp [g,heap,fetch,Step.seqList,Step.exec,Banks.left_reg,Banks.put_right,addr,rootAt,
      split.read read,split.read key]
  change (fetch save).exec (t.base.extend t.extra) = some (t.base.extend g) at ev
  rw [Store.extend_base] at ev
  refine ⟨g,(Step.sound _ _ ev).1,a,r,read,key,?_⟩
  simp +decide [g]

theorem runs {d root I K u k h J G b p xs flip f} {t : Store (TableWidth+N) 10}
    (rep : SpineCoreRep d root I K u k h) (legal : PerturbedEdit I K b p xs J G flip)
    (split : Split t.heap h f)
    (ptr : t.reg (Fin.castAdd N (Start.editArg 0)) = .ptr (u p))
    (top : t.reg (Fin.castAdd N (Start.editArg 9)) = .ptr root) :
    ∃ g, (program save).Runs t (t.base.extend g) 5 t.size ∧ Remembered h (u p) root (g ∘ save) := by
  obtain ⟨x,at_⟩ := rep.layout
  exact viewRuns save (t:=t) ((show AtGraph d root I K u k h x from at_).view p) legal split ptr top

end Remembered

end DCH.Unified.Merger.PhysMergerFinal.Finish
