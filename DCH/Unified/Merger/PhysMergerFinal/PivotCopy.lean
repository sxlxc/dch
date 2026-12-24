module
public import DCH.Unified.Merger.PhysMergerFinal.Recall
import Mathlib.Tactic

/-! The snapshot stays in its original registers. A single temporary
tagged row provides the same three scalar fields at a fresh address. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger DisjointCore MergerBands
open FingerTree24Mut (Step)
open TieBookWrapper (Heap Row)
open scoped Classical

abbrev CopyWidth := RecallWidth + 1
abbrev CopyMem := Store CopyWidth 10

def copyAddr (t : CursorMem) := t.heap.keys.sup Nat.succ

def copied (t : CursorMem) (v : Loc) : CopyMem :=
  ⟨((record t v).extend (fun _ : Fin 1 => .ptr (copyAddr t))).reg,
    t.heap.insert (copyAddr t) (cutPointRow v.point)⟩

def copySlot : Fin CopyWidth := Banks.right RecallWidth 1 0

def copyField (i : Fin 3) : Fin CopyWidth :=
  Fin.castAdd 1 (Banks.right (CursorWidth+1) 3 i)

def copyPivotStep : Step CopyWidth 10 :=
  .seqList [.alloc copySlot,.write copySlot 0 (copyField 0),
    .write copySlot 1 (copyField 1),.write copySlot 2 (copyField 2)]

def copyPivot := copyPivotStep.toRoutine copySlot

def freePivotCopy := (Step.free (F:=10) copySlot).toRoutine copySlot

variable (t : CursorMem) (v : Loc)

theorem copyAddr_fresh : copyAddr t ∉ t.heap := FingerTree24Mut.fresh_notMem_heap _

theorem copied_contains : CertRefine.Seed.Contains t.heap (copied t v).heap := by
  intro i row lk
  have ne : i ≠ copyAddr t := fun e =>
    copyAddr_fresh t (e ▸ Finmap.mem_of_lookup_eq_some lk)
  exact (Finmap.lookup_insert_of_ne _ ne).trans lk

theorem copied_tagged : SymbolicCreate.TaggedPointRow (copied t v).heap (copyAddr t) v.point :=
  ⟨_,Finmap.lookup_insert _,rfl,rfl,rfl⟩

theorem copied_size : (copied t v).size = t.size + 1 :=
  FingerTree24Mut.keys_insert_card_of_notMem _ (FingerTree24Mut.fresh_notMem _)

theorem copied_slot : (copied t v).reg copySlot = .ptr (copyAddr t) :=
  Banks.right_reg _ (fun _ : Fin 1 => .ptr (copyAddr t)) t.heap 0

theorem copied_reg (i : Fin RecallWidth) :
    (copied t v).reg (Fin.castAdd 1 i) = (record t v).reg i :=
  Banks.left_reg _ (fun _ : Fin 1 => .ptr (copyAddr t)) t.heap i

theorem copied_field (i : Fin 3) : (copied t v).reg (copyField i) = oldFields v i := by
  rw [copyField,copied_reg]
  exact Banks.right_reg _ (oldFields v) t.heap i

private theorem copy_alloc (scratch : Word) :
    Function.update ((record t v).extend (fun _ : Fin 1 => scratch)).reg copySlot
      (.ptr (copyAddr t)) = (copied t v).reg := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have ne : Fin.castAdd 1 j ≠ copySlot := by
      intro eq
      have h : j.val = RecallWidth+0 := congrArg Fin.val eq
      exact j.isLt.ne h
    rw [Function.update_of_ne ne,copied_reg]
    exact Banks.left_reg _ (fun _ : Fin 1 => scratch) t.heap j
  obtain rfl := Subsingleton.elim j 0
  exact (Function.update_self _ _ _).trans (copied_slot t v).symm

private theorem written (p : PerturbCmp.TaggedPoint) :
    Function.update (Function.update (Function.update (fun _ : Fin 10 => Word.nil)
      0 (.scalar p.pt.1)) 1 (.scalar p.pt.2)) 2 (.scalar p.tag.code) = cutPointRow p := by
  funext j
  fin_cases j <;> simp +decide [cutPointRow]

private theorem copy_exec (scratch : Word) :
    copyPivotStep.exec ((record t v).extend (fun _ : Fin 1 => scratch)) = some (copied t v) := by
  have alloc : (Step.alloc (F:=10) copySlot).exec
      ((record t v).extend (fun _ : Fin 1 => scratch)) =
      some ⟨(copied t v).reg,t.heap.insert (copyAddr t) (fun _ => .nil)⟩ := by
    rw [Step.exec_alloc,←copy_alloc t v scratch]
    rfl
  apply Step.exec_seq alloc
  have x : (copied t v).reg (copyField 0) = .scalar v.point.pt.1 := copied_field t v 0
  have y : (copied t v).reg (copyField 1) = .scalar v.point.pt.2 := copied_field t v 1
  have tag : (copied t v).reg (copyField 2) = .scalar v.point.tag.code := copied_field t v 2
  simp [Step.exec,Step.seqList,copied_slot,x,y,tag,written]
  rfl

theorem copyPivot_runs (scratch : Word) :
    copyPivot.Runs ((record t v).extend (fun _ : Fin 1 => scratch)) (copied t v) 7 (t.size+1) :=
  (Step.sound _ _ (copy_exec t v scratch)).1

/-- Subsequent work may change other heap rows and registers, provided the
temporary pointer remains in the extra slot. -/
theorem freePivotCopy_runs {s : CopyMem} {i : ℕ} (ptr : s.reg copySlot = .ptr i)
    (mem : i ∈ s.heap) :
    freePivotCopy.Runs s {s with heap := s.heap.erase i} 1 s.size :=
  (Step.sound _ _ (Step.exec_free _ ptr mem)).1

theorem copied_free_runs :
    freePivotCopy.Runs (copied t v)
      ((record t v).extend (fun _ : Fin 1 => .ptr (copyAddr t))) 1 (t.size+1) := by
  obtain ⟨_,lk,_⟩ := copied_tagged t v
  have go := freePivotCopy_runs (copied_slot t v) (Finmap.mem_of_lookup_eq_some lk)
  have eq : (copied t v).heap.erase (copyAddr t) = t.heap := by
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = copyAddr t
    · subst i
      rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr (copyAddr_fresh t)]
    rw [Finmap.lookup_erase_ne e]
    exact Finmap.lookup_insert_of_ne _ e
  rw [copied_size,eq] at go
  exact go

end DCH.Unified.Merger.PhysMergerFinal.Start
