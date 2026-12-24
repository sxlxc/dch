module
public import DCH.Unified.Merger.DisjointCoreCreate.Restore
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

open TieBookWrapper (volume)
namespace Bands

def both : Code := .seq (pin 8) (generate false)
  (.seq (pin 8) (inCore (save.toRoutine 8)) (generate true))

def unwind : Code := .seq (pin 8) release
  (.seq (pin 8) (inCore (load.toRoutine 8)) release)

structure Both (I : Inputs) (s t : Bank) : Prop where
  stages : ∃ y z i, Generated I false s.heap y ∧ Keeps s y 9 ∧ Saved y z i ∧
    Generated I true z.heap t ∧ Keeps z t 9
  vacant : slot s 4 = .nil
  bound : t.size ≤ s.size+801*volume I

variable {s t : Bank} {I : Inputs}

theorem both_runs (legal : I.Legal) (input : InputsAt I s) (nil : slot s 4 = .nil) :
    ∃ t, both.Runs s t ((rate+rate+17)*volume I) (s.size+801*volume I) ∧ Both I s t := by
  obtain ⟨y,one,g,keep⟩ := linear legal input false
  obtain ⟨z,i,two,b⟩ := save_runs y
  obtain ⟨t,three,r,h⟩ := linear legal (b.input (retain input g.sub keep (by decide))) true
  have ysize := one.output_size
  have zsize : z.size ≤ y.size+1 := two.output_size
  have tsize := three.output_size
  have pos : 1 ≤ volume I := by unfold volume;omega
  have cap : z.size + 400*volume I ≤ s.size+801*volume I := by omega
  have out := tsize.trans cap
  exact ⟨_,(Routine.seq_runs _ one (Routine.seq_runs _ two three)).mono
    (by simp only [Nat.add_mul];omega) (max_le (by omega) (max_le (by omega) cap)),⟨⟨_,_,_,g,keep,b,r,h⟩,nil,out⟩⟩

theorem Both.unwind_runs (a : Both I s t) :
    ∃ v, unwind.Runs t v (5710*volume I) t.size ∧ v.heap = s.heap ∧ Keeps s v 9 := by
  obtain ⟨y,z,i,l,k,b,r,h⟩ := a.stages
  obtain ⟨q,j,one,hq,keep,cost⟩ := r.release_runs
  obtain ⟨u,two,hu,eq⟩ := restore_runs b ((k 4 (by decide)).trans a.vacant)
    hq (fun i hi => (keep i).trans (h i hi))
  obtain ⟨v,j',three,hv,kv,cost'⟩ := (recovery l hu eq).release_runs
  have qsize := one.output_size
  have usize : u.size ≤ q.size := two.output_size
  have zsize : q.size = z.size := by rw [Store.size,hq];rfl
  have pos : 1 ≤ volume I := by unfold volume;omega
  have le := a.bound
  change j + 7*z.size ≤ _ at cost
  change j' + 7*s.size ≤ _ at cost'
  have len : j' + 7*s.size ≤ 7*z.size+42 := cost'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (usize.trans zsize.le)) 42)
  refine ⟨_,(Routine.seq_runs _ one (Routine.seq_runs _ two three)).mono
    (by omega) (max_le le_rfl (max_le qsize (usize.trans qsize))),hv,?_⟩
  intro i hi
  exact (kv i).trans ((congrArg (fun m : Mem => m.reg ⟨i.val,by omega⟩) eq).trans (k i hi))

theorem Both.sub (a : Both I s t) : SymbolicCreate.HeapSub s.heap t.heap := by
  obtain ⟨_,_,_,l,_,b,r,_⟩ := a.stages
  exact fun i w e => r.sub i w (b.sub i w (l.sub i w e))

theorem Both.keep (a : Both I s t) (j : Port) (hj : j.val < 9) (ne : j ≠ 4) :
    slot t j = slot s j := by
  obtain ⟨_,_,_,_,k,b,_,h⟩ := a.stages
  exact (h j hj).trans ((b.keep j hj ne).trans (k j hj))

end Bands
end DCH.Unified.Merger.DisjointCoreCreate
