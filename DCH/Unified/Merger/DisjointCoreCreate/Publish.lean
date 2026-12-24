module
public import DCH.Unified.Merger.DisjointCoreCreate.Mounted
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name Tape Split values Returned reverse_runs leftRead)
open DisjointCore.Report (init peek current Path publish loop_runs)
namespace Mounted
variable {d : Directory} {root : ℕ} {I : Inputs} {x : Data} {u : Name} {h f : Heap} {s : Mem}

theorem mount_runs (part : Split s.heap h f) (body : Assembled x h)
    (heads : Heads s x) (names : ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I ∅ p),
      v.point = real ∅ (Tie.leader I ∅ p) p ∧ v.addr = u p)
    (order : PublicOrder x.hull I u) (bases : Bases d I x h)
    (dir : DirStored10 d f I.points) :
    ∃ t r g, (mount.toRoutine 8).Runs s t 19 (s.size+1) ∧ Split t.heap g f ∧
      t.reg 9 = .ptr r ∧ Mounted d I x u r g := by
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
    body.mount fr,⟨?_,bases.inj,bases.realBase⟩,names,order⟩
  intro p m
  obtain ⟨_,lk,_⟩ := dir.1 p m
  exact fun bad => (part.insert nf (headerRow x)).sep _ (Finmap.mem_keys.mp bad)
    (Finmap.mem_of_lookup_eq_some lk)

theorem init_runs (rep : Mounted d I x u root h) (heap : s.heap = h ∪ f)
    (cur : s.reg 9 = .ptr root) :
    ∃ t, (init.toRoutine 8).Runs s t 13 s.size ∧ t.heap = s.heap ∧ t.reg 9 = s.reg 9 ∧
      t.reg 0 = .nil ∧ t.reg 8 = .nil ∧ Path (values d I ∅ u) h (t.reg 1) I.visible ∧
      t.reg 2 = current (values d I ∅ u) I.visible := by
  obtain ⟨r,a,b,c,x,y,z,lk,e,la,ab,lb,bc,lc,path⟩ := rep.start
  obtain ⟨j,q,eq,rd,bq⟩ := peek path
  let t := (((s.put 0 .nil).put 8 .nil).put 1 (z 9)).put 2 (q 0)
  have read {i row} (l : h.lookup i = some row) : s.heap.lookup i = some row := by
    rw [heap];exact leftRead l
  have ev : init.exec s = some t := by
    simp +decide [init,Step.seqList,Step.exec,Store.put,t,cur,read lk,e,read la,ab,
      read lb,bc,read lc,eq,read rd]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [t,Store.put,path,bq]

theorem publish_runs (rep : Mounted d I x u root h) (heap : s.heap = h ∪ f)
    (sep : h.Disjoint f) (cur : s.reg 9 = .ptr root) :
    ∃ t, publish.Runs s t (32*I.visible.length+23) (s.size+I.visible.length) ∧
      t.reg 9 = .ptr root ∧ Returned (values d I ∅ u) t.heap h f (t.reg 0) I.visible := by
  obtain ⟨z,go,hz,rz,zero,nil,path,base⟩ := Mounted.init_runs rep heap cur
  have part : Split z.heap ∅ (h ∪ f) := ⟨by rw [hz,heap,Finmap.empty_union],TieBookWrapper.emptySep _⟩
  have empty : Tape (values d I ∅ u) ∅ (z.reg 0) [] := ⟨[],by simp,by simp,zero,.nil⟩
  obtain ⟨y,a,run,split,tape,ry⟩ := loop_runs part empty path base nil
  rw [List.append_nil] at tape
  obtain ⟨w,b,rev,final,result,_,_,_,rw9⟩ := reverse_runs split tape
  rw [List.reverse_reverse] at result
  have sy := run.output_size
  have sw := rev.output_size
  have zs := go.output_size
  rw [List.length_reverse] at rev
  refine ⟨_,(Routine.seq_runs 8 go (Routine.seq_runs 8 run
    (Routine.seq_runs 8 rev (rCopy_runs w 1 0)))).mono (by omega) (by omega),?_,
    ⟨b,final.eq,final.sep,sep,?_⟩⟩
  · simp +decide [Store.put,rw9,ry,rz,cur]
  simpa [Store.put] using result

end Mounted

end DCH.Unified.Merger.DisjointCoreCreate
