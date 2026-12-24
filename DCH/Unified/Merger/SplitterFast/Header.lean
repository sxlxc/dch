module
public import DCH.Unified.Merger.SplitterFast.Ready
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (number)

def snap (v : Regs) (j : Bool) : Record :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (fun _ => Word.nil) 0 (v 0)) 1 (v 24)) 2 (v 25)) 3 (v 6)) 4 (v 7)) 5 (v 8)) 6 (v 9)) 7 (v 10)) 8 (v 11)) 9 (.scalar (number j))

def Header (j : Bool) (w : Word) (v : Regs) (a h : Rows) :=
  ∃ i, w = .ptr i ∧ i ∉ a ∧ h = a.insert i (snap v j)

def saveStep (j : Bool) : Micro := .seqList [.alloc 31,.const (number j) 29,
  .write 31 0 0,.write 31 1 24,.write 31 2 25,.write 31 3 6,.write 31 4 7,.write 31 5 8,.write 31 6 9,.write 31 7 10,.write 31 8 11,
  .write 31 9 29,.copy 31 0,.clear 29]
def pack (j : Bool) := (saveStep j).toRoutine 27
def loadStep : Micro := .seqList [.copy 0 31,
  .read 31 0 0,.read 31 1 24,.read 31 2 25,.read 31 3 6,.read 31 4 7,.read 31 5 8,.read 31 6 9,.read 31 7 10,.read 31 8 11,
  .read 31 9 29,.free 31,.const 1 28,.clear 27]
def unpack := loadStep.toRoutine 27
def Same (u v : Regs) := ∀ i : Fin 32, i ∈ [0,24,25,6,7,8,9,10,11] → u i = v i

variable {s : Mem} {a h f : Rows} {j : Bool} {w : Word} {v : Regs}

theorem Header.card (r : Header j w v a h) : h.keys.card = a.keys.card+1 := by
  obtain ⟨_,_,fresh,rfl⟩ := r
  exact keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m))

theorem pack_runs (j : Bool) (heap : s.heap = a ∪ f) (d : a.Disjoint f) :
    ∃ t h, (pack j).Runs s t 27 (s.size+1) ∧ t.heap = h ∪ f ∧ h.Disjoint f ∧
      t.reg 29 = .nil ∧ Header j (t.reg 0) s.reg a h := by
  let i := s.heap.keys.sup Nat.succ
  let row := snap s.reg j
  let t : Mem := ⟨((((s.put 31 (.ptr i)).put 29 (.scalar (number j))).put 0 (.ptr i)).put 29 .nil).reg,s.heap.insert i row⟩
  have ev : (saveStep j).exec s = some t := by
    simp +decide [saveStep,Step.seqList,Step.exec,Store.put,t,row,i,snap]
  have fresh : i ∉ a ∪ f := by rw [←heap];exact fresh_notMem_heap _
  have na : i ∉ a := fun m => fresh (Finmap.mem_union.mpr (.inl m))
  have nf : i ∉ f := fun m => fresh (Finmap.mem_union.mpr (.inr m))
  have eq : t.heap = a.insert i row ∪ f := by change s.heap.insert i row = _;rw [heap,Finmap.insert_union]
  exact ⟨t,_,(Step.sound _ _ ev).1,eq,rows_disjoint_insert_left d nf,by simp [t,Store.put],
    ⟨i,by simp +decide [t,Store.put],na,rfl⟩⟩

structure Restored (s t : Mem) (v : Regs) (j : Bool) : Prop where
  same : Same t.reg v
  tag : t.reg 29 = .scalar (number j)
  nil : t.reg 27 = .nil
  unit : t.reg 28 = .scalar 1
  red : t.reg 4 = s.reg 4
  blue : t.reg 5 = s.reg 5

theorem unpack_runs (r : Header j (s.reg 0) v a h) (heap : s.heap = h ∪ f)
    (d : h.Disjoint f) :
    ∃ t, unpack.Runs s t 27 s.size ∧ t.heap = a ∪ f ∧ a.Disjoint f ∧ Restored s t v j := by
  obtain ⟨i,addr,fresh,rfl⟩ := r
  let row := snap v j
  have nf : i ∉ f := d _ (Finmap.mem_insert.mpr (.inl rfl))
  have df : a.Disjoint f := fun k m => d k (Finmap.mem_insert.mpr (.inr m))
  have ng : i ∉ a ∪ f := fun m => (Finmap.mem_union.mp m).elim fresh nf
  have eq : s.heap = (a ∪ f).insert i row := by rw [heap,Finmap.insert_union]
  have del : s.heap.erase i = a ∪ f := by
    rw [eq]
    apply Finmap.ext_lookup
    intro k
    by_cases e : k = i
    · subst k;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr ng]
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  have lk : s.heap.lookup i = some row := by rw [eq,Finmap.lookup_insert]
  have ex : ∃ t, loadStep.exec s = some t ∧ t.heap = a ∪ f ∧ Restored s t v j := by
    simp +decide [loadStep,Step.seqList,Step.exec,addr,Store.put,lk,
      Finmap.mem_of_lookup_eq_some lk,del]
    constructor
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [row,snap]
    all_goals simp +decide [row,snap]
  obtain ⟨t,ev,out,k⟩ := ex
  exact ⟨t,(Step.sound _ _ ev).1,out,df,k⟩
