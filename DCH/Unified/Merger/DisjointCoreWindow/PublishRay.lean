module
public import DCH.Unified.Merger.DisjointCoreWindow.FinalFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open TieBookWrapper (Mem)
open DisjointCoreFront (bank)

def loadRay : Step 35 10 := .seqList [.copy 32 0,.copy 3 1,.copy 33 3,.copy 34 4]
def publishRay (high : Bool) : Routine 35 10 :=
  .seq 8 (Ray.build.bank 19) (.seq 8 (loadRay.toRoutine 8) (((enqueue high).toRoutine 8).bank 19))
def publishRayRoutine (high : Bool) : Routine R_win 10 := ((publishRay high).bank 89).bank spare

def queueHeap (h : Heap) (z : SiteData) (high : Bool) (p q first last next stop : Word) :=
  let e := boundary z high
  (h.insert e.addr (boundRow e stop)).insert z.addr (siteRow z p q first last next)

structure SiteReady (h : Heap) (z : SiteData) (high : Bool) (p q : Word) : Prop where
  site : h.lookup z.addr = some (siteRow z p q)
  bound : h.lookup (boundary z high).addr = some (boundRow (boundary z high))
  diff : z.addr ≠ (boundary z high).addr

variable {h f : Heap} {z : SiteData} {p q : Word} {s : Wide} {high : Bool} {cs : List ℕ}

theorem enqueue_frame {m : Mem} (ready : SiteReady h z high p q)
    (sp : Split m.heap h f) (cur : m.reg 0 = .ptr z.addr) :
    ∃ t, ((enqueue high).toRoutine 8).Runs m t 11 m.size ∧ t.reg 3 = .ptr z.addr ∧
      Split t.heap (queueHeap h z high p q (m.reg 1) (m.reg 2) (m.reg 3) (m.reg 4)) f := by
  let e := boundary z high
  let t : Mem := ⟨((m.put 5 (.ptr e.addr)).put 3 (.ptr z.addr)).reg,
    queueHeap m.heap z high p q (m.reg 1) (m.reg 2) (m.reg 3) (m.reg 4)⟩
  have tag : (siteRow z p q) (if high then 3 else 2) = .ptr e.addr := by cases high <;> rfl
  have endRow : Function.update (boundRow e) 3 (m.reg 4) = boundRow e (m.reg 4) := by
    funext i;fin_cases i <;> rfl
  have next : Function.update (Function.update (Function.update (siteRow z p q) 7 (m.reg 1))
      8 (m.reg 2)) 9 (m.reg 3) = siteRow z p q (m.reg 1) (m.reg 2) (m.reg 3) := by
    funext i;fin_cases i <;> rfl
  have lk : m.heap.lookup e.addr = some (boundRow e) := sp.read ready.bound
  have ne : z.addr ≠ e.addr := ready.diff
  have ev : (enqueue high).exec m = some t := by
    simp +decide [enqueue,Step.seqList,Step.exec,Store.put,cur,sp.read ready.site,tag,lk,endRow,
      Finmap.lookup_insert_of_ne _ ne,next,t,queueHeap]
    rfl
  exact ⟨t,(Step.sound _ _ ev).1,rfl,
    (sp.insert (sp.sep _ (Finmap.mem_of_lookup_eq_some ready.bound)) _).insert
      (sp.sep _ (Finmap.mem_of_lookup_eq_some ready.site)) _⟩

theorem publishRay_runs (ready : SiteReady h z high p q) (sp : Split s.heap h f)
    (cur : s.reg 32 = .ptr z.addr) (input : Ray.Input s.heap (s.reg 1) (s.reg 0) cs) :
    ∃ t rays first last, (publishRay high).Runs s t (16*cs.length+27) (s.size+cs.length) ∧
      t.reg 3 = .ptr z.addr ∧ Ray.RowsAt rays first last .nil cs.reverse ∧
      rays.keys.card = cs.length ∧ rays.Disjoint f ∧
      Split t.heap (queueHeap h z high p q first last (s.reg 33) (s.reg 34)) (rays ∪ f) := by
  obtain ⟨v,g,go,split,rows,size⟩ := Ray.build_runs (s:=s.base (R:=16) (K:=19)) input
  have call := Ray.build.bank_runs (DisjointCoreFront.bank s) go
  unfold DisjointCoreFront.bank at call
  rw [Store.extend_base] at call
  let w := v.extend (DisjointCoreFront.bank s)
  let y := (((w.put 0 (w.reg 32)).put 1 (w.reg 3)).put 3 (w.reg 33)).put 4 (w.reg 34)
  have load : (loadRay.toRoutine 8).Runs w y 7 w.size := (Step.sound _ _ rfl).1
  change Split v.heap g s.heap at split
  rw [sp.eq] at split
  obtain ⟨part,dis⟩ := split.swap sp.sep
  obtain ⟨t,run,head,frame⟩ := enqueue_frame (m:=y.base (R:=16) (K:=19)) ready part cur
  have done_ := ((enqueue high).toRoutine 8).bank_runs (DisjointCoreFront.bank y) run
  unfold DisjointCoreFront.bank at done_
  rw [Store.extend_base] at done_
  have sz : w.size ≤ s.size + cs.length := call.output_size
  exact ⟨_,g,_,_,(Routine.seq_runs 8 call (Routine.seq_runs 8 load done_)).mono
    (by omega) (max_le le_rfl (max_le sz sz)),head,rows,size,dis,frame⟩

theorem publishRayRoutine_runs {v : Store R_win 10}
    (ready : SiteReady h z high p q) (sp : Split v.heap h f)
    (cur : (mainBank v).reg 32 = .ptr z.addr)
    (input : Ray.Input v.heap ((mainBank v).reg 1) ((mainBank v).reg 0) cs) :
    ∃ t rays first last, (publishRayRoutine high).Runs v t (16*cs.length+27) (v.size+cs.length) ∧
      (mainBank t).reg 3 = .ptr z.addr ∧ Ray.RowsAt rays first last .nil cs.reverse ∧
      rays.keys.card = cs.length ∧ rays.Disjoint f ∧
      Split t.heap (queueHeap h z high p q first last ((mainBank v).reg 33)
        ((mainBank v).reg 34)) (rays ∪ f) := by
  obtain ⟨y,g,i,j,go,head,rows,size,dis,frame⟩ := publishRay_runs ready sp cur input
  let extra := (detailBank v).reg
  have run := (publishRay high).bank_runs extra go
  rw [show (mainBank v).extend extra = windowBank v from Store.extend_base (R:=35) (K:=89) _] at run
  let ext := v.extra (R:=124) (K:=spare)
  have call := ((publishRay high).bank 89).bank_runs ext run
  rw [show (windowBank v).extend ext = v from Store.extend_base _] at call
  refine ⟨_,g,i,j,call,?_,rows,size,dis,frame⟩
  unfold mainBank leftStore windowBank
  rw [Store.base_extend,Store.base_extend];exact head

end DCH.Unified.Merger.DisjointCoreWindow
