module
public import DCH.Unified.Merger.DisjointCoreCreate.FindRetreat
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge
namespace Find

def inward := loop 9 8 step
def setup : Micro := .seqList [.read 0 1 6,.copy 1 7,.clear 8,.copy 1 9,.const 1 14,.const (-1) 15]
def machine := seq (lift (setup.toRoutine 8)) (seq outward (seq (lift (restart.toRoutine 8)) inward))
def rate := pushRate + stepRate + 20

variable {s : Mem} {x : Data} {p q u b : Loc} {n : ℕ}

theorem inward_runs (ls : ∀ b, Lane x s.heap b) (at_ : At s u b) (act : Hunt x p q u b n) :
    ∃ t a y v c, Run inward s t ((stepRate+2)*(n+1)+1) s.size ∧ t.heap = s.heap ∧
      Partner x p q a y v c ∧ Hit t a y v c := by
  have live : s.reg 9 ≠ s.reg 8 := by rw [at_.nil];exact at_.more
  induction act generalizing s with
  | hit f =>
    obtain ⟨t,go,h,r⟩ := step_runs ls at_ f.left f.right
    rw [ite_eq_left (show Rise _ _ _ _ from f.rise)] at r
    have sz : t.size = s.size := by rw [Store.size,h];rfl
    exact ⟨t,_,_,_,_,(more live go (done r.end_)).mono (by omega) (by omega),h,f,r⟩
  | left l r no which _ ih =>
    obtain ⟨t,go,h,j⟩ := step_runs ls at_ l r
    rw [ite_eq_right no,ite_eq_left which] at j
    have sz : t.size = s.size := by rw [Store.size,h];rfl
    obtain ⟨z,a,y,v,c,run,hp,out⟩ := ih (by rw [h];exact ls) j (by rw [j.nil];exact j.more)
    exact ⟨z,a,y,v,c,(more live go run).mono (by rw [Nat.mul_add _ (_+1),Nat.mul_one];omega)
      (by omega),hp.trans h,out⟩
  | right l r no which _ ih =>
    obtain ⟨t,go,h,j⟩ := step_runs ls at_ l r
    rw [ite_eq_right no,ite_eq_right which] at j
    have sz : t.size = s.size := by rw [Store.size,h];rfl
    obtain ⟨z,a,y,v,c,run,hp,out⟩ := ih (by rw [h];exact ls) j (by rw [j.nil];exact j.more)
    exact ⟨z,a,y,v,c,(more live go run).mono (by rw [Nat.mul_add _ (_+1),Nat.mul_one];omega)
      (by omega),hp.trans h,out⟩

theorem machine_runs (ls : ∀ b, Lane x s.heap b) (inc : x.hull ⊆ x.all) (trace : Plan x p q n)
    (left : s.reg 0 = .ptr p.addr) (right : s.reg 1 = .ptr q.addr) :
    ∃ t a y v c, Run machine s t (rate*(n+2)) s.size ∧ t.heap = s.heap ∧
      Partner x p q a y v c ∧ Hit t a y v c := by
  obtain ⟨u,w,i,j,next_,front,back,sz⟩ := trace.steps
  obtain ⟨_,lk,ptr⟩ := (Back.link (ls _) next_).1
  let m := (((((s.put 6 (.ptr u.addr)).put 7 (.ptr q.addr)).put 8 .nil).put
    9 (.ptr q.addr)).put 14 (value .gt)).put 15 (value .lt)
  have one : (setup.toRoutine 8).Runs s m 11 s.size := (Step.sound _ _
    (by simp +decide [setup,Step.seqList,Step.exec,m,Store.put,left,right,lk,ptr,value,
      DCH.Perturb.Sparse.Physical.encode])).1
  have start : At m u q := ⟨rfl,rfl,rfl,by simp +decide [m,Store.put],rfl,rfl⟩
  obtain ⟨z,two,h,f,g,k,l,r⟩ := outward_runs (s:=m) ls start (inc (mixed_mem trace.link).2.1) next_.mem.2 front
  let y := z.put 9 (z.reg 6)
  have three : (restart.toRoutine 8).Runs z y 1 z.size := (Step.sound _ _ rfl).1
  have e : y.heap = s.heap := h
  have ready : At y w q := ⟨f,g,k,by change z.reg 6 ≠ _;simp [f],l,r⟩
  obtain ⟨t,a,u',v,c,four,end_,res⟩ := inward_runs (by rw [e];exact ls) ready back
  have sy : y.size = s.size := by rw [Store.size,e];rfl
  have sm : m.size = s.size := rfl
  have nz : z.size = y.size := rfl
  refine ⟨t,a,u',v,c,((bank one).then (two.then ((bank three).then four))).mono ?_ (by omega),
    end_.trans e,res⟩
  have d := Nat.mul_le_mul_left pushRate (show i ≤ n by omega)
  have b := Nat.mul_le_mul_left stepRate (show j ≤ n by omega)
  simp only [rate,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end Find
end DCH.Unified.Merger.DisjointCoreCreate
