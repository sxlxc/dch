module

public import DCH.Unified.Merger.MergerBands.Direction
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Init

def fields : List Slot := [(3,2),(4,3),(5,2),(6,2),(7,3),(8,2),(9,9)]

def heads (s : Mem) : Row := fun i => if i = 9 then s.reg 10 else s.reg (Fin.castLE (by decide) i)

def set (a b : Row) : Row :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update a 3 (b 3)) 4 (b 4)) 5 (b 5))
      6 (b 6)) 7 (b 7)) 8 (b 8)) 9 (b 9)

def attach : Step 16 10 := .seqList [
  .write 9 3 3,.write 9 4 4,.write 9 5 5,.write 9 6 6,.write 9 7 7,.write 9 8 8,.write 9 9 10]

theorem attach_runs {s : Mem} {root : ℕ} {old : Row} (ptr : s.reg 9 = .ptr root)
    (lk : s.heap.lookup root = some old) :
    (attach.toRoutine 8).Runs s ⟨s.reg,s.heap.insert root (set old (heads s))⟩ 13 s.size := by
  have ev : attach.exec s = some ⟨s.reg,s.heap.insert root (set old (heads s))⟩ := by
    simp +decide [attach,Step.seqList,Step.exec,ptr,lk,set,heads]
  exact (Step.sound _ _ ev).1

theorem extend {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base extra : Rows 10} {h : Row} (src : Sources d root I loc base)
    (data : Blocks h fields extra) (sep : base.Disjoint extra) :
    ∃ old, base.lookup root = some old ∧
      Layout d root I loc ((base ∪ extra).insert root (set old h)) := by
  obtain ⟨dir,core,l,r,xs,ys,x,y,rep,left,right,_,_,rl,dc,fresh,rfl⟩ := src.parts
  let old := directoryRow (.ptr dir) y x
  let hdr := set old h
  have root' : root ∉ extra := sep _ (Finmap.mem_insert.mpr (.inl rfl))
  have rest : (r ∪ l ∪ core).Disjoint extra :=
    fun i m => sep i (Finmap.mem_insert.mpr (.inr m))
  obtain ⟨de,ce⟩ := rows_disjoint_union_left.mp rest
  obtain ⟨re,le⟩ := rows_disjoint_union_left.mp de
  rw [Finmap.mem_union,not_or] at fresh
  have tail : Blocks hdr fields extra := data.congr (by
    intro z m
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hdr,set])
  have dis : (r ∪ l ∪ extra).Disjoint (core.insert root hdr) := by
    apply rows_disjoint_comm
    apply rows_disjoint_insert_left
    · exact rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dc,ce⟩
    simpa [Finmap.mem_union] using And.intro fresh.1 root'
  refine ⟨old,Finmap.lookup_insert _,core,r ∪ l ∪ extra,dir,hdr,rep,
    by simp [hdr,set,old,directoryRow],fresh.2,?_,dis,?_⟩
  · rw [rows_union_assoc]
    exact .cons (rows_disjoint_union_right.mpr ⟨rl,re⟩) right.keys right.nd
      (by simpa [hdr,set,old,directoryRow] using right.path)
      (.cons le left.keys left.nd (by simpa [hdr,set,old,directoryRow] using left.path) tail)
  change ((r ∪ l ∪ core).insert root old ∪ extra).insert root hdr = _
  rw [← rows_insert_union root',SymbolicCreate.heap_insert_insert,rows_union_assoc (r ∪ l),
    rows_union_comm ce,← rows_union_assoc,rows_union_comm
      (rows_disjoint_union_left.mpr ⟨dc,rows_disjoint_comm ce⟩),
    rows_insert_union (by simp [Finmap.mem_union,fresh.1,root']),rows_union_comm (rows_disjoint_comm dis)]

theorem publishBands_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base extra frame : Rows 10} {s : Mem} (src : Sources d root I loc base)
    (data : Blocks (heads s) fields extra) (sep : base.Disjoint extra)
    (heap : s.heap = base ∪ extra ∪ frame) (df : (base ∪ extra).Disjoint frame)
    (ptr : s.reg 9 = .ptr root) :
    ∃ t owned, (attach.toRoutine 8).Runs s t 13 s.size ∧ t.reg = s.reg ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧ Layout d root I loc owned ∧
      owned.keys = base.keys ∪ extra.keys ∧
      owned.keys.card = 3*(I.left.length+I.right.length)+10+extra.keys.card := by
  obtain ⟨old,lk,layout⟩ := extend src data sep
  have m : root ∈ base := Finmap.mem_iff.mpr ⟨_,lk⟩
  have both : root ∈ base ∪ extra := Finmap.mem_union.mpr (.inl m)
  have rd : s.heap.lookup root = some old := by
    rw [heap,Finmap.lookup_union_left both,Finmap.lookup_union_left m,lk]
  refine ⟨_,_,attach_runs ptr rd,rfl,?_,rows_disjoint_insert_left df (df _ both),layout,?_,?_⟩
  · change s.heap.insert root _ = _
    rw [heap,rows_insert_union (df _ both)]
  · rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr both),Finmap.keys_union]
  rw [keys_insert_card_of_mem _ both,rows_union_card sep,src.live_space]

end Init
end DCH.Unified.Merger.MergerBands
