module

public import DCH.JoinDelete.LocatorRetire
import Mathlib.Tactic

/-! Copy one field on precisely a guarded list segment. Used to preserve
each published merger handle across the source-thread splice. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.FieldSweep
open PointerMachine FingerTree.Code Merger.Physical SourceSplice
open ExtractorMove (Local)
open scoped Classical

def action (src dst : Fin 9) : Fragment := .straight [.read 2 src 4,.put ⟨2,dst,4⟩,.read 2 1 2]
def walk (src dst : Fin 9) := (action src dst).repeatUntil 2 3
def program (src dst : Fin 9) : Routine 10 9 := ⟨(walk src dst).length,(walk src dst).first,(walk src dst).code⟩

private theorem run (src dst : Fin 9) (xs : List ℕ) (stop : Word) (m : Memory) (data : ℕ→Word)
    (nd : xs.Nodup) (toNext : dst≠1) (diff : src≠dst) (chain : Links m.heap 1 xs stop)
    (arg : m.regs 2=nextAt xs stop) (bound : m.regs 3=stop) (before : ∀ a∈xs,Word.ptr a≠stop)
    (values : ∀ a∈xs,FingerTree.Code.read m.heap a src=some (data a)) :
    ∃ n, (walk src dst).Runs m n (6*xs.length+1) m.heap.keys.card ∧ Preserves m.heap n.heap dst ∧
      (∀ i∈xs,FingerTree.Code.read n.heap i dst=some (data i)) ∧
      (∀ i∉xs,n.heap.lookup i=m.heap.lookup i) ∧ (∀ j : Fin 10,j≠2 → j≠4 → n.regs j=m.regs j) := by
  induction xs generalizing m with
  | nil => exact ⟨m,Fragment.empty _ _ _ m (arg.trans bound.symm),.refl ..,by simp,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨row,lk,next⟩ := fetch chain.1
    have val : row src=data a := by simpa [FingerTree.Code.read,lk] using values a List.mem_cons_self
    have cur : m.regs 2=.ptr a := arg
    let r := Function.update row dst (data a)
    let h := m.heap.insert a r
    let n : Memory := ⟨Function.update (Function.update m.regs 4 (data a)) 2 (nextAt xs stop),h⟩
    have one : runOps m [.read 2 src 4,.put ⟨2,dst,4⟩,.read 2 1 2]=some n := by
      simp [runOps,Op.apply,change,cur,lk,val,Function.update,Ne.symm toNext,next,r,h,n]
    have step : (action src dst).Runs m n 4 m.heap.keys.card := by simpa [action,Op.allocations] using Fragment.straight_run one
    have frame : Preserves m.heap n.heap dst := .edit lk ..
    obtain ⟨z,go,keep,wrote,rest,regs⟩ := ih n (List.nodup_cons.mp nd).2 (chain.2.copy (fun i _ => frame.2 i 1 toNext.symm))
      (by simp [n]) bound (fun i hi => before i (.tail _ hi)) (fun i hi => (frame.2 i src diff).trans (values i (.tail _ hi)))
    refine ⟨z,(Fragment.again (action src dst) 2 3 (by simp [cur,bound,before a List.mem_cons_self]) step go).weaken
      (by simp;omega) (by simp [frame.1]),frame.trans keep,?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|mem
      · simp [FingerTree.Code.read,rest i (List.nodup_cons.mp nd).1,n,h,r]
      · exact wrote i mem
    · intro i hi
      exact (rest i (fun ho => hi (.tail _ ho))).trans (Finmap.lookup_insert_of_ne _ (fun eq => hi (eq ▸ List.mem_cons_self)))
    · intro i n2 n4
      exact (regs i n2 n4).trans (by simp [n,Function.update_of_ne n2,Function.update_of_ne n4])

theorem program_runs (src dst : Fin 9) (xs : List ℕ) (stop : Word) (m : Local) (data : ℕ→Word)
    (nd : xs.Nodup) (toNext : dst≠1) (diff : src≠dst) (chain : Links m.heap 1 xs stop)
    (arg : m.reg 2=nextAt xs stop) (bound : m.reg 3=stop) (before : ∀ a∈xs,Word.ptr a≠stop)
    (values : ∀ a∈xs,FingerTree.Code.read m.heap a src=some (data a)) :
    ∃ n, (program src dst).Runs m n (6*xs.length+1) m.size ∧ Preserves m.heap n.heap dst ∧
      (∀ i∈xs,FingerTree.Code.read n.heap i dst=some (data i)) ∧
      (∀ i∉xs,n.heap.lookup i=m.heap.lookup i) ∧ (∀ j : Fin 10,j≠2 → j≠4 → n.reg j=m.reg j) := by
  obtain ⟨n,go,frame,fields,away,regs⟩ := run src dst xs stop ⟨m.reg,m.heap⟩ data nd toNext diff chain arg bound before values
  exact ⟨⟨n.regs,n.heap⟩,⟨(walk src dst).last,(walk src dst).halt,go⟩,frame,fields,away,regs⟩

end DCH.JoinDelete.Physical.FieldSweep
