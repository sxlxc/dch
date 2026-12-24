module
public import DCH.Unified.Merger.DisjointCore.Report
public import DCH.Unified.Merger.DisjointCore.Mount
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split values Returned volume)
open FingerTree24Mut (Step)

def mount : Micro := .seqList [.alloc 9,.write 9 0 0,.write 9 1 1,.write 9 2 2,
  .write 9 3 3,.write 9 4 4,.write 9 5 5,.write 9 6 6,.write 9 7 7,.write 9 8 8]

def Heads (s : Mem) (x : Data) :=
  ∀ i : Fin 9, s.reg (Fin.castAdd 7 i) = headerRow x (Fin.castSucc i)

def charge (I : Inputs) (x : Data) := MergerCharges.priced extra_core I x.selected x.reserve

variable {d : Directory} {I : Inputs} {u : Point → ℕ} {x : Data} {s : Mem} {h f : Heap}

def Published (d : Directory) (I : Inputs) (u : Point → ℕ) (x : Data) (r : ℕ) (g : Heap) :=
  Graph x r g ∧ Logical x I ∅ u ∧ Bases d I x g

theorem mount_runs (part : Split s.heap h f) (body : Assembled x h)
    (heads : Heads s x) (logical : Logical x I ∅ u) (bases : Bases d I x h)
    (dir : DirStored10 d f I.points) :
    ∃ t r g, (mount.toRoutine 8).Runs s t 19 (s.size+1) ∧ Split t.heap g f ∧
      t.reg 9 = .ptr r ∧ Published d I u x r g := by
  let i := s.heap.keys.sup Nat.succ
  let t : Mem := ⟨(s.put 9 (.ptr i)).reg,s.heap.insert i (headerRow x)⟩
  have ev : mount.exec s = some t := by
    simp +decide [mount,Step.seqList,Step.exec,t,i,Store.put]
    congr 1
    funext j
    fin_cases j
    · exact heads 0
    · exact heads 1
    · exact heads 2
    · exact heads 3
    · exact heads 4
    · exact heads 5
    · exact heads 6
    · exact heads 7
    · exact heads 8
    rfl
  obtain ⟨fr,nf⟩ := part.fresh (i:=i) (fresh_notMem_heap _)
  refine ⟨t,i,_,(Step.sound _ _ ev).1,part.insert nf (headerRow x),by simp [t,Store.put],
    body.mount fr,logical,⟨?_,bases.inj,bases.realBase⟩⟩
  intro p m
  obtain ⟨_,lk,_⟩ := dir.1 p m
  exact fun bad => (part.insert nf (headerRow x)).sep _ (Finmap.mem_keys.mp bad)
    (Finmap.mem_of_lookup_eq_some lk)

def publishCore : Code := .seq 8 (mount.toRoutine 8) Report.publish

theorem publishCore_runs (part : Split s.heap h f) (body : Assembled x h)
    (heads : Heads s x) (logical : Logical x I ∅ u) (bases : Bases d I x h)
    (dir : DirStored10 d f I.points) :
    ∃ t r g, publishCore.Runs s t (32*I.visible.length+43) (s.size+1+I.visible.length) ∧
      t.reg 9 = .ptr r ∧ Published d I u x r g ∧
      Returned (values d I ∅ u) t.heap g f (t.reg 0) I.visible := by
  obtain ⟨z,r,g,go,split,cur,rep⟩ := mount_runs part body heads logical bases dir
  obtain ⟨t,run,root,out⟩ := Report.publish_runs
    (show DraftRep d r I ∅ u (charge I x) g from ⟨x,rep.1,rep.2.1,rep.2.2,rfl⟩) split.eq split.sep cur
  have sz := go.output_size
  exact ⟨_,_,_,(Routine.seq_runs 8 go run).mono (by omega) (by omega),root,rep,out⟩

end DCH.Unified.Merger.DisjointCore
