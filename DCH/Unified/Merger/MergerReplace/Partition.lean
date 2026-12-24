module

public import DCH.Unified.Merger.MergerReplace.Trim
public import DCH.Unified.Merger.MergerReplace.JoinProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Probe
open SplitterIO SymbolicApply
open FingerTree24SplitJoin (Rep)
open Color (port)

def switch : Splitter.Micro := .seqList [
  .copy 0 29,.copy 24 30,.copy 25 31,.copy 7 0,.copy 8 24,.copy 9 25]
def separate : Splitter.Code := .seq 27 (switch.toRoutine 27) trim
def finish : Splitter.Code := .seq 27 ((Step.clear 27).toRoutine 27)
  (ifEq 29 27 (Routine.skip 32 10) separate)

/-- A paused handle or an exact partition, with the pivot retained only
on the left. Left endpoints are saved in 29–31 and right endpoints in
0, 24 and 25. No logical occurrence is charged twice. -/
def Partition (es : Entries) (c : ProtectedColoring es.length) (s : Splitter.Mem)
    (f : Rows 10) (phi : ℕ) :=
  (s.reg 29 = .nil ∧ (∀ i, ¬ c.Uncolored i) ∧
    ∃ h, s.heap = h ∪ f ∧ h.Disjoint f ∧ physSplitter.closed (s.reg 0) es c phi h) ∨
  ∃ i x l r p q, c.Uncolored i ∧ (es.take i).getLast? = some x ∧
    s.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧
    Rep (s.reg 29) (s.reg 30) (s.reg 31) (es.take i) p l ∧
    Rep (s.reg 0) (s.reg 24) (s.reg 25) (es.drop i) q r ∧ phi = physSplitter.scale*(p+q)

variable {es : Entries} {c : ProtectedColoring es.length} {p q i phi : ℕ}
    {l r f : Rows 10} {x : ℝ × Word}

theorem separate_runs {s : Splitter.Mem} (hit : c.Uncolored i) (last : (es.take i).getLast? = some x)
    (first : (es.drop (i-1)).head? = some x) (heap : s.heap = l ∪ r ∪ f)
    (dis : l.Disjoint r) (sep : (l ∪ r).Disjoint f)
    (left : Rep (s.reg 0) (s.reg 24) (s.reg 25) (es.take i) p l)
    (right : Rep (s.reg 7) (s.reg 8) (s.reg 9) (es.drop (i-1)) q r) :
    ∃ t z w, separate.Runs s t w s.size ∧ Partition es c t f z ∧
      w+z ≤ physSplitter.scale*(p+q)+trimCost+12 := by
  let u := (((((s.put 29 (s.reg 0)).put 30 (s.reg 24)).put 31 (s.reg 25)).put
    0 (s.reg 7)).put 24 (s.reg 8)).put 25 (s.reg 9)
  have go : (switch.toRoutine 27).Runs s u 11 s.size :=
    (Step.sound _ _ (by simp +decide [switch,Step.seqList,Step.exec,u,Store.put])).1
  have n : i-1 < es.length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h] at first
    contradiction
  have eq : es.drop (i-1) = x::es.drop i := by
    rw [List.drop_eq_getElem_cons n] at first ⊢
    rw [Option.some.inj first,Nat.sub_add_cancel (by have := hit.1;omega)]
  rw [eq] at right
  have rep : Rep (u.reg 0) (u.reg 24) (u.reg 25) (x::es.drop i) q r := by
    simpa +decide [u,Store.put] using right
  obtain ⟨lf,rf⟩ := rows_disjoint_union_left.mp sep
  rw [rows_union_comm dis,rows_union_assoc] at heap
  obtain ⟨t,g,y,w,run,out,dg,tail,save,bill⟩ := trim_runs rep heap
    (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dis,rf⟩)
  obtain ⟨gl,gf⟩ := rows_disjoint_union_right.mp dg
  rw [← rows_union_assoc,rows_union_comm gl] at out
  refine ⟨t,physSplitter.scale*(p+y),_,(Routine.seq_runs 27 go run).mono le_rfl
    (max_le le_rfl go.output_size),.inr ⟨i,x,l,g,p,y,hit,last,out,rows_disjoint_comm gl,
      rows_disjoint_union_left.mpr ⟨lf,gf⟩,?_,tail,rfl⟩,?_⟩
  · rw [save 29 (by decide),save 30 (by decide),save 31 (by decide)]
    simpa +decide [u,Store.put] using left
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem finish_runs {s : Color.State} (a : Reply physSplitter.closed physSplitter.scale es c s f phi) :
    ∃ t z w, finish.Runs (s.base (R:=32) (K:=MarkRegs)) t w s.size ∧
      Partition es c t f z ∧ w+z ≤ phi+(trimCost+15) := by
  let b := s.base (R:=32) (K:=MarkRegs)
  let u := b.put 27 .nil
  have go : ((Step.clear 27 : Splitter.Micro).toRoutine 27).Runs b u 1 s.size :=
    (Step.sound _ _ rfl).1
  have sz : u.size = s.size := rfl
  have keep (j : Fin 32) (n : j ≠ 27) : u.reg j = s.reg (port j) :=
    Function.update_of_ne n ..
  have nil : u.reg 27 = .nil := by simp [u,Store.put]
  rcases a with ⟨flag,none,h,heap,sep,closed⟩|⟨flag,i,x,l,r,p,q,hit,last,first,_,_,heap,dis,sep,left,right,fee⟩
  · have empty := (keep 29 (by decide)).trans flag
    exact ⟨u,phi,_,(Routine.seq_runs 27 go (ifEq_true (empty.trans nil.symm)
      (Routine.skip_runs u))).mono le_rfl (by omega),.inl ⟨empty,none,h,heap,sep,
        (keep 0 (by decide)).symm ▸ closed⟩,by omega⟩
  have ne : u.reg 29 ≠ u.reg 27 := by rw [keep _ (by decide),flag,nil];simp
  obtain ⟨t,z,w,run,out,bill⟩ := separate_runs (s:=u) hit last first heap dis sep
    (by rw [keep 0 (by decide),keep 24 (by decide),keep 25 (by decide)];exact left)
    (by rw [keep 7 (by decide),keep 8 (by decide),keep 9 (by decide)];exact right)
  exact ⟨t,z,_,(Routine.seq_runs 27 go (ifEq_false ne run)).mono le_rfl (by omega),out,by omega⟩

end Probe

end DCH.Unified.Merger.MergerReplace
