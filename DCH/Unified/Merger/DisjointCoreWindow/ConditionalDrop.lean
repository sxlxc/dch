module
public import DCH.Unified.Merger.DisjointCoreWindow.KeepDefinition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open FingerTree24Mut (Step)
open SymbolicApply
variable {a : Anchors} {u : IncidentRec} {h f : Heap} {s : Store R_win 10} {x : Data}

def savePoint : Routine R_win 10 := ((keepThree.toRoutine 8).bank 89).bank spare
def conditionalDrop : Routine R_win 10 :=
  .branch (.equal (win 6) (win 8)) lateDrop savePoint

theorem conditionalDrop_runs (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg (win 16) = .ptr a.pivot.node) (nil : s.reg (win 8) = .nil)
    (test : s.reg (win 6) = .nil ↔ ¬ Uses x a) :
    ∃ t, conditionalDrop.Runs s t 34 s.size ∧ Split t.heap (stripped a u h) (retained x a ∪ f) ∧
      (retained x a).Disjoint f ∧ Dropped a (mainBank s) (mainBank t) ∧
      (detailBank t).reg = (detailBank s).reg ∧
      t.reg (markBank centerAliveReg) = s.reg (markBank centerAliveReg) := by
  by_cases used : Uses x a
  case neg =>
    have br : (Comparison.equal (win 6) (win 8)).target s = some true := by
      simp [Comparison.target,nil,test.mpr used]
    obtain ⟨t,go,hp,post⟩ := lateDrop_runs rd sp node
    have run := Routine.branch_runs (P:=lateDrop) (Q:=savePoint) br go
    rw [retained,ite_eq_right used,Finmap.empty_union]
    exact ⟨t,run.mono (by decide) (max_le le_rfl le_rfl),hp,Finmap.disjoint_empty _,post⟩
  have br : (Comparison.equal (win 6) (win 8)).target s = some false := by
    simp [Comparison.target,nil,test,used]
  obtain ⟨y,ev,hp,drop⟩ := keepThree_exec (s:=mainBank s) rd sp node nil
  obtain ⟨out,dis⟩ := keepThree_split (s:=mainBank s) rd sp used
  rw [← hp] at out
  have go : (keepThree.toRoutine 8).Runs (mainBank s) y 33 s.size := (Step.sound _ _ ev).1
  let extra := (detailBank s).reg
  have run := (keepThree.toRoutine 8).bank_runs extra go
  rw [show (mainBank s).extend extra = windowBank s from Store.extend_base (R:=35) (K:=89) _] at run
  let ext := s.extra (R:=124) (K:=spare)
  have call := ((keepThree.toRoutine 8).bank 89).bank_runs ext run
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  refine ⟨_,(Routine.branch_runs (P:=lateDrop) (Q:=savePoint) br call).mono le_rfl
    (max_le le_rfl le_rfl),out,dis,?_,?_,?_⟩
  · unfold mainBank leftStore windowBank
    rw [Store.base_extend,Store.base_extend];exact drop
  · unfold detailBank rightStore windowBank
    rw [Store.base_extend]
    funext i
    exact MergerBands.Banks.right_reg y.reg extra y.heap i
  change ((y.extend extra).extend ext).reg (Fin.natAdd 124 (Fin.castLE mark_room centerAliveReg)) = _
  simp only [Store.extend,Fin.addCases_right]
  rfl

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
