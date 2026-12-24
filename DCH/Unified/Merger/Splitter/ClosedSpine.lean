module
public import DCH.Unified.Merger.Splitter.ClosedCode
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

abbrev Regs := Fin 32 → Word
def slots : List (Fin 32) := [0,24,25,26,6,7,8,9,10,11,12,13]

inductive Spine (a : Rows) (v : Regs) : List (Fin 32) → Word → Rows → Prop
  | nil : Spine a v [] .nil a
  | cons {is i w g b} {r : Record} (tail : Spine a v is w g) (fresh : b ∉ g)
      (val : r 0 = v i) (link : r 9 = w) : Spine a v (i::is) (.ptr b) (g.insert b r)

variable {a f g : Rows} {v : Regs} {is : List (Fin 32)} {w : Word}

theorem Spine.card (sp : Spine a v is w g) : g.keys.card = a.keys.card+is.length := by
  induction sp with
  | nil => simp
  | cons _ fresh _ _ ih =>
    rw [keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),ih,List.length_cons];omega

theorem Spine.index (sp : Spine a v is w g) : Scan.Index a w is.length g := by
  induction sp with
  | nil => exact .nil
  | cons _ fresh _ link ih => exact .cons ih fresh link

def push (i : Fin 32) : Micro :=
  .seqList [.alloc 30,.write 30 0 i,.write 30 9 31,.copy 30 31]
def pop (i : Fin 32) : Micro :=
  .seqList [.read 31 0 i,.read 31 9 30,.free 31,.copy 30 31]

def save : List (Fin 32) → Code
  | [] => Assignment.routine (.clear 31) 10
  | i::is => Routine.seq 27 (save is) ((push i).toRoutine 27)

def load : List (Fin 32) → Code
  | [] => .skip 32 10
  | i::is => Routine.seq 27 ((pop i).toRoutine 27) (load is)

theorem save_runs {s : Mem} (heap : s.heap = a ∪ f) (disj : a.Disjoint f)
    (safe : ∀ i ∈ is, i.val < 30) :
    ∃ t g, (save is).Runs s t (8*is.length+1) (s.size+is.length) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Spine a s.reg is (t.reg 31) g ∧
      ∀ i : Fin 32, i.val < 30 → t.reg i = s.reg i := by
  induction is with
  | nil =>
    exact ⟨s.put 31 .nil,a,Assignment.runs rfl,heap,disj,by simp [Store.put];exact .nil,
      fun i hi => by simp [Store.put,Function.update_of_ne (show i ≠ 31 by omega)]⟩
  | cons i is ih =>
    obtain ⟨u,g,run,h,d,sp,keep⟩ := ih (fun j m => safe j (by simp [m]))
    let b := u.heap.keys.sup Nat.succ
    let r : Record := Function.update (Function.update (fun _ => Word.nil) 0 (s.reg i)) 9 (u.reg 31)
    let t : Mem := ⟨Function.update (Function.update u.reg 30 (.ptr b)) 31 (.ptr b),u.heap.insert b r⟩
    have li := safe i (by simp)
    have ex : (push i).exec u = some t := by
      simp +decide [push,Step.seqList,Step.exec,Store.put,t,b,r,keep i li,
        Function.update_of_ne (show i ≠ 30 by omega)]
    have add : ((push i).toRoutine 27).Runs u t 7 (u.size+1) := (Step.sound _ _ ex).1
    have fresh : b ∉ g ∪ f := by rw [←h];exact fresh_notMem_heap _
    have ng : b ∉ g := fun m => fresh (Finmap.mem_union.mpr (.inl m))
    have nf : b ∉ f := fun m => fresh (Finmap.mem_union.mpr (.inr m))
    have eq : t.heap = (g.insert b r) ∪ f := by change u.heap.insert b r = _;rw [h,Finmap.insert_union]
    have := run.output_size
    refine ⟨t,_,(Routine.seq_runs 27 run add).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),eq,rows_disjoint_insert_left d nf,?_,?_⟩
    · simp only [t,Function.update_self]
      exact .cons sp ng (by simp +decide [r]) (by simp [r])
    · intro j hj
      simp [t,Function.update_of_ne (show j ≠ 31 by omega),Function.update_of_ne (show j ≠ 30 by omega),keep j hj]

theorem load_runs {s : Mem} (sp : Spine a v is w g) (heap : s.heap = g ∪ f)
    (disj : g.Disjoint f) (head : s.reg 31 = w) (safe : ∀ i ∈ is, i.val < 30) :
    ∃ t, (load is).Runs s t (8*is.length) s.size ∧ t.heap = a ∪ f ∧ a.Disjoint f ∧
      ∀ i : Fin 32, i.val < 30 → t.reg i = if i ∈ is then v i else s.reg i := by
  induction sp generalizing s with
  | nil => exact ⟨s,Routine.skip_runs _,heap,disj,fun _ _ => by simp⟩
  | @cons is i w g b r _ fresh val link ih =>
    have nf : b ∉ f := disj _ (Finmap.mem_insert.mpr (.inl rfl))
    have d : g.Disjoint f := fun j m => disj j (Finmap.mem_insert.mpr (.inr m))
    have ng : b ∉ g ∪ f := fun m => (Finmap.mem_union.mp m).elim fresh nf
    have eq : s.heap = (g ∪ f).insert b r := by rw [heap,Finmap.insert_union]
    have del : s.heap.erase b = g ∪ f := by
      rw [eq]
      apply Finmap.ext_lookup
      intro j
      by_cases e : j = b
      · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr ng]
      rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
    let u : Mem := ⟨Function.update (Function.update (Function.update s.reg i (v i)) 30 w) 31 w,g ∪ f⟩
    have li := safe i (by simp)
    have lk : s.heap.lookup b = some r := by rw [eq,Finmap.lookup_insert]
    have ex : (pop i).exec s = some u := by
      simp +decide [pop,Step.seqList,Step.exec,u,Store.put,head,lk,val,link,
        Function.update_of_ne (show (31 : Fin 32) ≠ i by omega),Finmap.mem_of_lookup_eq_some lk,del]
    have run : ((pop i).toRoutine 27).Runs s u 7 s.size := (Step.sound _ _ ex).1
    obtain ⟨t,rest,ht,dt,keep⟩ := ih (s:=u) rfl d (by simp [u]) (fun j m => safe j (by simp [m]))
    have := run.output_size
    refine ⟨t,(Routine.seq_runs 27 run rest).mono (by rw [List.length_cons];omega) (by omega),ht,dt,?_⟩
    intro j hj
    rw [keep j hj]
    by_cases e : j = i
    · subst j;simp [u,Function.update_of_ne (show i ≠ 30 by omega),Function.update_of_ne (show i ≠ 31 by omega)]
    simp [u,e,Function.update_of_ne (show j ≠ 30 by omega),Function.update_of_ne (show j ≠ 31 by omega)]

end DCH.Unified.Merger.Splitter.ClosedTree
