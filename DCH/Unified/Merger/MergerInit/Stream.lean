module

public import DCH.Unified.Merger.MergerInit.Iteration
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep
open DCH.Perturb.Sparse.Physical (encode)

open Machine Ray

def collect := loop 0 15 iteration

theorem collect_runs {s : Mem} {f : Rows 10} {ms : List Marker} {prev : Option TaggedPoint}
    {xs : List TaggedPoint} {c l r : Slider} (a : Live s f ms prev xs c l r) :
    ∃ t h, Run collect s t (effort c l r xs.length) (s.size+4*xs.length) ∧
      Data f h t (remaining c l r prev xs ms) := by
  induction xs generalizing s c l r ms prev with
  | nil =>
    have empty : s.reg 0 = .nil := a.src.head
    obtain ⟨h,data⟩ := a.data
    exact ⟨s,h,(done (p:=iteration) (empty.trans a.ctx.nil.symm)).mono
      (by unfold effort;omega) (by omega),by simpa [remaining,origins,Ray.trace] using data⟩
  | cons p xs ih =>
    obtain ⟨_,_,ptr,_⟩ := a.src.peek
    have ne : s.reg 0 ≠ s.reg 15 := by simp [ptr,a.ctx.nil]
    obtain ⟨u,m,z,v,w,k,go,next,eq,work⟩ := iteration_runs a
    obtain ⟨t,h,run,out⟩ := ih next
    have sz := go.size
    rw [eq] at out
    exact ⟨t,h,(more ne go run).mono work (by rw [List.length_cons];omega),out⟩

def init : Step 16 10 := .seqList [.copy 1 4,.copy 1 6,.copy 1 8,.clear 1,.clear 3,
  .clear 5,.clear 7,.clear 9,.clear 10,.clear 15,.const (-1) 14]

theorem init_runs {s : Mem} {A B : List TaggedPoint} (x : Renew.Cursor s.heap (s.reg 0) A)
    (y : Renew.Cursor s.heap (s.reg 1) B) (ne : B ≠ []) :
    ∃ t, Run (lift (init.toRoutine 15)) s t 21 s.size ∧
      Live t s.heap [] none A (start B) (start B) (start B) := by
  let t := ((((((((((s.put 4 (s.reg 1)).put 6 (s.reg 1)).put 8 (s.reg 1)).put 1 .nil).put 3 .nil).put 5
    .nil).put 7 .nil).put 9 .nil).put 10 .nil).put 15 .nil).put 14 (value .lt)
  have ev : init.exec s = some t := by simp +decide [init,Step.seqList,Step.exec,t,Store.put,value,encode]
  have data : Data s.heap s.heap t [] :=
    ⟨⟨∅,by simp,fun _ m _ => Finmap.notMem_empty m,
      by rw [show t.reg 9 = .nil by simp +decide [t,Store.put]];exact .empty _⟩,
      ∅,[],by simp [t,Store.put],fun _ m _ => Finmap.notMem_empty m,by simp,by simp,
      show t.reg 10 = .nil by simp +decide [t,Store.put],.nil⟩
  refine ⟨t,bank (Step.sound _ _ ev).1,⟨_,data⟩,?_,?_,⟨?_,?_⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩,ne,ne⟩,⟨?_,?_⟩⟩
  all_goals simp +decide [mid,left,right,t,Store.put,Maybe,start]
  all_goals first | exact Chain.cursor x | exact Chain.cursor y

structure Output (f : Rows 10) (s : Mem) (ms : List Marker) : Prop where
  rows : ∃ a g, s.heap = g ∪ (a ∪ f) ∧ a.Disjoint f ∧ g.Disjoint (a ∪ f) ∧
    Selection.ListHeap 9 a (s.reg 9) ∧ Selection.ListHeap 2 g (s.reg 0)
  stream : Selection.Candidates s.heap (s.reg 0) ms

def reverseRows : CertRefine.Program := reverseSpine 2 10 0 1 15

theorem restore {s : Mem} {f h : Rows 10} {ms : List Marker} (a : Data f h s ms.reverse) :
    ∃ t, Run (lift reverseRows) s t (9*ms.length+5) s.size ∧ Output f t ms := by
  obtain ⟨g,ids,eq,sep,k,n,path,payload⟩ := a.stack
  obtain ⟨t,v,run,heap,dis,keys,sp,save,_,_,reg⟩ := reverseSpine_runs 2 10 0 1 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq sep k n path
  have len := payload.length_eq
  rw [List.length_reverse] at len
  rw [← len] at run
  have cells : List.Forall₂ (Payload h v) ms ids.reverse := by
    have rev {ms ids} (p : List.Forall₂ (Payload h g) ms ids) :
        List.Forall₂ (Payload h g) ms.reverse ids.reverse := by
      induction p with
      | nil => exact .nil
      | cons x _ ih =>
        rw [List.reverse_cons,List.reverse_cons]
        have snoc {xs ys m i} (q : List.Forall₂ (Payload h g) xs ys) (a : Payload h g m i) :
            List.Forall₂ (Payload h g) (xs ++ [m]) (ys ++ [i]) := by
          induction q with
          | nil => exact .cons a .nil
          | cons e _ z => exact .cons e z
        exact snoc ih x
    have r := rev payload
    rw [List.reverse_reverse] at r
    exact r.imp (fun _ _ p => p.lift (fun _ _ => id) (save _))
  have rows := payload_stream (k:=t.heap) sp cells
    (by rw [heap];exact fun _ _ => under dis)
    (by rw [heap];exact fun _ _ l => (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l)).trans l)
  obtain ⟨b,rfl,db,bl⟩ := a.cols
  exact ⟨t,bank run,⟨b,v,heap,db,dis,by rw [reg 9 (by decide) (by decide) (by decide) (by decide)];exact bl,
    ids.reverse,by rw [keys,k,List.toFinset_reverse],List.nodup_reverse.mpr n,sp⟩,rows⟩

def routine := seq (lift (init.toRoutine 15)) (seq collect (lift reverseRows))

def rate := 3*unitCost + predClock polyOrient + 160

theorem length_markers (A B : List TaggedPoint) : (markers A B).length ≤ A.length := by
  have size (l r : Slider) (ns : List Node) : (Ray.trace l r ns).length = ns.length := by
    induction ns generalizing l r with
    | nil => rfl
    | cons n ns ih => simp [Ray.trace,ih]
  have len (a : Option TaggedPoint) (c : Slider) (xs : List TaggedPoint) :
      (origins a c xs).length ≤ xs.length := by
    induction xs generalizing a c with
    | nil => exact le_rfl
    | cons p xs ih =>
      have z := ih (some p) (advance p c)
      rw [origins,List.length_cons];split <;> first | exact Nat.succ_le_succ z | exact z.trans (Nat.le_succ _)
  rw [markers,size];exact len ..

private theorem total (u o m a b : ℕ) (le : m ≤ a) :
    21+1+((3*u+o+120)*a+u*(b+b+b)+1+1+(9*m+5)) ≤ (3*u+o+160)*(1+a+b) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  omega

theorem routine_runs {s : Mem} {A B : List TaggedPoint} (x : Renew.Cursor s.heap (s.reg 0) A)
    (y : Renew.Cursor s.heap (s.reg 1) B) (ne : B ≠ []) :
    ∃ t, Run routine s t (rate*(1+A.length+B.length)) (s.size+4*A.length) ∧
      Output s.heap t (markers A B) := by
  obtain ⟨u,one,a⟩ := init_runs x y ne
  obtain ⟨v,h,two,b⟩ := collect_runs a
  have eq : remaining (start B) (start B) (start B) none A [] = (markers A B).reverse :=
    List.append_nil _
  rw [eq] at b
  obtain ⟨t,three,out⟩ := restore b
  have su := one.size
  have sv := two.size
  exact ⟨_,(one.then (two.then three)).mono (total _ _ _ _ _ (length_markers A B)) (by omega),out⟩

end Sweep
end DCH.Unified.Merger.MergerInit
