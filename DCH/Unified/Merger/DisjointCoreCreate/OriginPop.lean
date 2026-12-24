module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginCursor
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

open MergerBands.Gaps SymbolicCreate
namespace Origins
variable {B : MergerInit.Retain.Book} {x : Data}

def finish : Micro := .seq (.copy 2 5) (.copy 1 4)
def popEntry : Micro := .seqList [.copy 2 5,.read 3 0 2,.copy 2 4,.read 3 2 3]
def pop : TieBookWrapper.Code := .branch (.equal 3 8)
  (.seq 8 (finish.toRoutine 8) (start.toRoutine 8)) (popEntry.toRoutine 8)

variable {s : Mem} {gs : List SymGap} {g : SymGap}

theorem pop_runs {f : Heap} (inc : HeapSub f s.heap) (p : At B f s (gs++[g])) :
    ∃ t, pop.Runs s t 13 s.size ∧ t.heap = s.heap ∧ At B f t gs ∧
      MergerInit.Retain.Col B f (t.reg 4) g.lo ∧ MergerInit.Retain.Col B f (t.reg 5) g.hi := by
  obtain ⟨nil,cur⟩ := p
  generalize e : gs++[g] = cs at cur
  generalize stop : s.reg 2 = stop_ at cur
  cases cur with
  | done => simp at e
  | active band left right entries =>
    rename_i lo hi bs xs
    subst stop_
    rcases unroll entries with ⟨ptr,rfl⟩|⟨i,r,x,y,ys,ptr,lk,c,next_,rfl⟩
    · rw [divide] at e
      obtain ⟨rfl,q⟩ := List.append_inj e (by simpa only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using congrArg List.length e)
      obtain rfl := List.singleton_inj.mp q
      let u := (s.put 5 (s.reg 2)).put 4 (s.reg 1)
      have one : (finish.toRoutine 8).Runs s u 3 s.size := (Step.sound _ _ rfl).1
      obtain ⟨t,run,hp,a,l,h⟩ := start_runs (s:=u) inc band nil
      have br : (Comparison.equal 3 8).target s = some true := by simp [Comparison.target,ptr,nil]
      refine ⟨_,(Routine.branch_runs br (Routine.seq_runs 8 one run)).mono le_rfl
        (max_le le_rfl (max_le le_rfl le_rfl)),hp,a,?_,?_⟩
      · rw [l];exact left
      rw [h];exact right
    rw [divide_snoc,← List.append_assoc] at e
    obtain ⟨eq,q⟩ := List.append_inj e (by simpa only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using congrArg List.length e)
    obtain rfl := List.singleton_inj.mp q
    let t := (((s.put 5 (s.reg 2)).put 2 (r 0)).put 4 (r 0)).put 3 (r 2)
    have ev : popEntry.exec s = some t := by
      simp +decide [popEntry,Step.seqList,Step.exec,t,Store.put,ptr,inc _ _ lk]
    have br : (Comparison.equal 3 8).target s = some false := by simp [Comparison.target,ptr,nil]
    rw [eq]
    exact ⟨_,(Routine.branch_runs br (Step.sound _ 8 ev).1).mono (by decide)
      (max_le le_rfl le_rfl),rfl,⟨nil,.active band left c next_⟩,c,right⟩

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
