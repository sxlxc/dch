module

public import DCH.Unified.Merger.PhysMergerImpl.Seek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


/-- Write one field of a live row. The saved value lets a read-only
operation restore the exact input heap, also for coincident endpoints. -/
def putField (h : Rows 10) (addr : ℕ) (f : Fin 10) (w : Word) :=
  match h.lookup addr with
  | none => h
  | some r => h.insert addr (Function.update r f w)

variable {h : Rows 10} {x y : ℕ} {r : Row} {f : Fin 10} {w : Word}

theorem get_put (rd : h.lookup x = some r) (y : ℕ) (i : Fin 10) (w : Word) :
    (putField h y i w).lookup x =
      some (if x = y then Function.update r i w else r) := by
  unfold putField
  by_cases eq : x = y
  · subst y; simp [rd]
  cases h.lookup y <;> simp [eq,rd,Finmap.lookup_insert_of_ne]

theorem undo_put (rd : h.lookup x = some r) (i : Fin 10) (w : Word) :
    putField (putField h x i w) x i (r i) = h := by
  have same : Function.update (Function.update r i w) i (r i) = r := by
    funext f
    by_cases e : f = i <;> simp [e]
  simp only [putField,rd,Finmap.lookup_insert,same]
  apply Finmap.ext_lookup
  intro a
  by_cases e : a = x
  · subst a; simp [rd]
  rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _ e]

def cut (h : Rows 10) (x y : ℕ) := putField (putField h x 3 .nil) y 4 .nil

def saveEnds : Step 16 10 :=
  .seqList [.read 0 3 4,.read 1 4 5,.clear 8,.write 0 3 8,.write 1 4 8]

def restoreEnds : Step 16 10 := .seq (.write 1 4 5) (.write 0 3 4)

theorem cut_runs {s : Mem} {l r : Row} (lo : s.reg 0 = .ptr x) (hi : s.reg 1 = .ptr y)
    (left : s.heap.lookup x = some l) (right : s.heap.lookup y = some r) :
    ∃ u v, (saveEnds.toRoutine 8).Runs s u 9 s.size ∧ u.heap = cut s.heap x y ∧
      (restoreEnds.toRoutine 8).Runs u v 3 u.size ∧ v.heap = s.heap := by
  let m := (if y = x then Function.update r 3 Word.nil else r)
  let a := putField s.heap x 3 .nil
  have rd : a.lookup y = some m := get_put right x 3 .nil
  have field : m 4 = r 4 := by unfold m; split <;> simp
  let u : Mem := ⟨(((s.put 4 (l 3)).put 5 (r 4)).put 8 .nil).reg,cut s.heap x y⟩
  let v : Mem := ⟨u.reg,s.heap⟩
  have eq : a = s.heap.insert x (Function.update l 3 .nil) := by simp [a,putField,left]
  have out : cut s.heap x y = a.insert y (Function.update m 4 .nil) := by
    change putField a _ _ _ = _
    rw [putField,rd]
  have start : saveEnds.exec s = some u := by
    have next := rd
    rw [eq] at next
    simp +decide [saveEnds,Step.seqList,Step.exec,Store.put,lo,hi,left,right,next,u,out,eq]
  have back : (cut s.heap x y).insert y (Function.update (Function.update m 4 .nil) 4 (r 4)) = a := by
    have z := undo_put rd 4 .nil
    rw [field,show putField a y 4 .nil = cut s.heap x y from rfl] at z
    rw [putField,out,Finmap.lookup_insert] at z
    rw [out];exact z
  have back' : a.insert x (Function.update (Function.update l 3 .nil) 3 (l 3)) = s.heap := by
    have z := undo_put left 3 .nil
    rw [show putField s.heap x 3 .nil = a from rfl,putField,eq,Finmap.lookup_insert] at z
    rw [eq];exact z
  have ly : (cut s.heap x y).lookup y = some (Function.update m 4 .nil) := by
    rw [out,Finmap.lookup_insert]
  have lx : a.lookup x = some (Function.update l 3 .nil) := by rw [eq,Finmap.lookup_insert]
  simp at back back'
  have stop : restoreEnds.exec u = some v := by
    simp +decide [restoreEnds,Step.exec,u,v,Store.put,lo,hi,ly,back,lx,back']
  exact ⟨u,v,(Step.sound _ 8 start).1,rfl,(Step.sound _ 8 stop).1,rfl⟩

end Link

end DCH.Unified.Merger.PhysMergerImpl
