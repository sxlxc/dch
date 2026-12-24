module
public import DCH.Unified.Merger.TieBookWrapper.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {M : DisjointPaddedMerger} {d : Directory} {dir k r : ℕ} {I : Inputs}
  {s : Mem} {c f : Heap} {m u : Name} {w : Word} {H : Finset Point} {xs : List Point}

def makeHeader : Micro := .seqList [.copy 9 2,.alloc 9,.write 9 0 2,.write 9 1 5]
def makeBook : Code := .seq 8 (rClear 5) (.seq 8 publish (makeHeader.toRoutine 8))

theorem makeHeader_runs (legal : I.Legal) (core : M.CoreRep d r I ∅ u k c)
    (stored : DirStored10 d f I.points) (cf : c.Disjoint f) (root : s.reg 9 = .ptr r)
    (a : Published (values d I ∅ u) d s (c ∪ f) (Tie.Book.scope I) m I.visible) :
    ∃ t dir, (makeHeader.toRoutine 8).Runs s t 7 (s.size+1) ∧ Output M d dir I k t f m I.visible := by
  obtain ⟨b,o,x,cb,bo,bk,out⟩ := a.layout cf
  let i := s.heap.keys.sup Nat.succ
  let t : Mem := ⟨((s.put 2 (.ptr r)).put 9 (.ptr i)).reg,s.heap.insert i (header r (s.reg 5))⟩
  have ev : makeHeader.exec s = some t := by
    simp +decide [makeHeader,Step.seqList,Step.exec,Store.put,t,i,root]
    congr 1;funext j;fin_cases j <;> rfl
  have fr : i ∉ s.heap := fresh_notMem_heap _
  rw [x.eq] at fr
  refine ⟨t,i,(Step.sound _ _ ev).1,assemble legal (.empty _) core stored cb bo x.sep fr bk
    (by simpa +decide [t,Store.put] using out) ?_ (by simp [t,Store.put])⟩
  exact congrArg (fun g : Heap => g.insert i (header r (s.reg 5))) x.eq

theorem makeBook_runs (legal : I.Legal) (core : M.CoreRep d r I ∅ u k c)
    (stored : DirStored10 d f I.points) (root : s.reg 9 = .ptr r)
    (ret : Returned (values d I ∅ u) s.heap c f (s.reg 0) I.visible) :
    ∃ t dir m, makeBook.Runs s t (47*I.visible.length+17) (s.size+2*I.visible.length+1) ∧
      Output M d dir I k t f m I.visible := by
  obtain ⟨a,e,dis,cf,tape⟩ := ret.parts
  let y := s.put 5 .nil
  have sp : Split y.heap a (∅ ∪ (c ∪ f)) := by rw [Finmap.empty_union];exact ⟨e,dis⟩
  have empty : Book (values d I ∅ u) ∅ (fun _ => 0) ∅ (y.reg 5) :=
    ⟨[],⟨rfl,rfl⟩,by simp [y,Store.put];rfl,by simp⟩
  obtain ⟨z,m,run,res,top,_⟩ := publish_runs (d:=d) sp (emptySep _)
    (by simpa +decide [y,Store.put] using tape) empty (Tie.Book.nodup I) (by simp) (fun _ _ => rfl)
  rw [Set.empty_union] at res
  obtain ⟨t,i,last,out⟩ := makeHeader_runs legal core stored cf (s:=z)
    (by simp +decide [top,y,Store.put,root]) res
  have sz := run.output_size
  have eq : y.size = s.size := rfl
  exact ⟨t,i,m,(Routine.seq_runs 8 (rClear_runs s 5) (Routine.seq_runs 8 run last)).mono
    (by omega) (by omega),out⟩

def finish : Micro := .write 9 1 5

theorem finish_runs (legal : I.Legal) (flags : Tie.Flags I H) (core : M.CoreRep d r I H u k c)
    (stored : DirStored10 d f I.points) (cf : c.Disjoint (f.insert dir (header r w)))
    (nf : dir ∉ f) (ptr : s.reg 9 = .ptr dir)
    (a : Published (values d I H u) d s (c ∪ f.insert dir (header r w)) (Tie.Book.scope I) m xs) :
    ∃ t, (finish.toRoutine 8).Runs s t 1 s.size ∧ Output M d dir I k t f m xs := by
  obtain ⟨b,o,x,cb,bo,bk,out⟩ := a.layout cf
  obtain ⟨eq,dis,n⟩ := mount x nf
  let t : Mem := ⟨s.reg,(c ∪ b ∪ o ∪ f).insert dir (header r (s.reg 5))⟩
  have ev : finish.exec s = some t := by
    simp [finish,Step.exec,ptr,eq,t]
    congr 1;funext j;fin_cases j <;> rfl
  exact ⟨t,(Step.sound _ _ ev).1,assemble legal flags core stored cb bo dis n bk out rfl ptr⟩

end DCH.Unified.Merger.TieBookWrapper
