module
public import DCH.Unified.Merger.TieBookWrapper.Tape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {h f : Heap} {v : Data} {S : Set Point} {name : Name} {p : Point}

def poke (i : Fin 16) (j : Fin 10) (k : Fin 16) : Code :=
  (Step.ifEq i 8 .skip (.write i j k)).toRoutine 8

theorem poke_runs (x : Split s.heap h f) {i k : Fin 16} (j : Fin 10) {n : Option ℕ}
    {w : Word} (atN : s.reg i = optPtr n) (val : s.reg k = w) (nil : s.reg 8 = .nil)
    (inside : ∀ a, n = some a → a ∈ h) :
    ∃ t, (poke i j k).Runs s t 2 s.size ∧ Split t.heap (updField h n j w) f ∧ t.reg = s.reg := by
  let t : Mem := ⟨s.reg,updField s.heap n j w⟩
  have ev : (Step.ifEq i 8 .skip (.write i j k)).exec s = some t := by
    cases n with
    | none => simp [Step.exec,atN,nil,optPtr,t]
    | some a =>
      obtain ⟨r,l⟩ := Finmap.mem_iff.mp (inside a rfl)
      simp [Step.exec,atN,nil,optPtr,x.read l,val,t,updField]
  exact ⟨t,(Step.sound _ _ ev).1,x.poke inside j w,rfl⟩

def allocate : Micro := .seqList [.alloc 7,.write 7 0 2,.write 7 1 3,.write 7 3 5,.write 7 4 4]
def push : Code := .seq 8 (allocate.toRoutine 8) (.seq 8 (poke 5 2 7) (rCopy 7 5))

theorem push_runs (x : Split s.heap h f) (a : Book v S name h (s.reg 5))
    (load : Loaded s (v p)) (new : p ∉ S) (nil : s.reg 8 = .nil) :
    ∃ t g name', push.Runs s t 14 (s.size+1) ∧ Split t.heap g f ∧
      Book v (insert p S) name' g (t.reg 5) ∧ t.reg 5 = .ptr (name' p) ∧
      (∀ q ∈ S, name' q = name q) ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧
      t.reg 2 = s.reg 2 ∧ t.reg 8 = .nil ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨n,e⟩ := a.headOpt
  rw [e] at a
  let i := s.heap.keys.sup Nat.succ
  let r := cell v p n none
  let u : Mem := ⟨(s.put 7 (.ptr i)).reg,s.heap.insert i r⟩
  have ev : allocate.exec s = some u := by
    simp +decide [allocate,Step.seqList,Step.exec,Store.put,i,u,e,load.base,load.inner,load.side]
    congr 1; funext j; fin_cases j <;> rfl
  have go : (allocate.toRoutine 8).Runs s u 9 (s.size+1) := (Step.sound _ _ ev).1
  obtain ⟨fr,nf⟩ := x.fresh (fresh_notMem_heap _)
  have inside := a.headMem
  obtain ⟨y,run,b,reg⟩ := poke_runs (s:=u) (i:=5) (k:=7) (x.insert nf r) 2
    (n:=n) (w:=.ptr i) (by simp +decide [u,Store.put,e]) (by simp [u,Store.put])
    (by simp +decide [u,Store.put,nil]) (fun j eq => Finmap.mem_insert.mpr (.inr (inside j eq)))
  have eq : updField (h.insert i r) n 2 (.ptr i) = (updField h n 2 (.ptr i)).insert i r := by
    cases n with
    | none => rfl
    | some j =>
      obtain ⟨z,l⟩ := Finmap.mem_iff.mp (inside j rfl)
      have ne : j ≠ i := fun e => fr (show i ∈ h from e ▸ inside j rfl)
      simp only [updField,Finmap.lookup_insert_of_ne _ ne,l]
      exact Finmap.insert_insert_of_ne _ ne.symm
  rw [eq] at b
  let t := y.put 5 (y.reg 7)
  have sz := go.output_size
  have sy := run.output_size
  refine ⟨t,_,Function.update name p i,
    (Routine.seq_runs 8 go (Routine.seq_runs 8 run (rCopy_runs y 7 5))).mono le_rfl (by omega),
    b,?_,?_,fun q m => Function.update_of_ne (show q ≠ p from fun e => new (e ▸ m)) ..,?_,?_,?_,?_,?_⟩
  · have q : t.reg 5 = .ptr i := by simp [t,Store.put,reg,u]
    rw [q]; exact a.push fr new
  all_goals simp +decide [t,Store.put,reg,u,nil]

end DCH.Unified.Merger.TieBookWrapper
