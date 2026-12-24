module
public import DCH.Unified.Merger.DisjointCoreFront.Pivot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open FingerTree24Mut (Step)
open TieBookWrapper (Split)
open InitLane (Wide)

def savePivot : Step 35 10 := .seqList [
  .read 0 3 16,.read 0 1 17,.read 0 8 18,.read 0 9 19,.read 0 6 20,.read 0 7 21,
  .read 0 5 22,.read 0 2 23,.read 22 3 24,.read 22 4 25,.copy 9 26,
  .read 0 0 4,.read 23 0 5,.read 23 1 6]

def freePivot : Step 35 10 := .seqList [.free 22,.free 23,.free 0,.copy 1 0]

def retirePivot : Routine 35 10 := .seq 8 (savePivot.toRoutine 8) (freePivot.toRoutine 8)

/-- The auxiliary bank survives calls to the packet and search builders. -/
structure Saved (a : Anchors) (root : Word) (regs : Fin 19 → Word) : Prop where
  lo : regs 0 = a.loLoc
  hi : regs 1 = a.hiLoc
  pre : regs 2 = a.preHull
  post : regs 3 = a.postHull
  incident : regs 4 = optPtr a.pivot.incident
  shortcut : regs 5 = optPtr a.pivot.shortcut
  node : regs 6 = .ptr a.pivot.node
  cache : regs 7 = .ptr a.pivot.cache
  west : regs 8 = a.loSearch
  east : regs 9 = a.hiSearch
  header : regs 10 = root

def bank (s : Wide) := s.extra (R:=16) (K:=19)

structure Loaded (a : Anchors) (s : Wide) : Prop where
  base : s.reg 4 = optPtr a.pivot.base
  x : s.reg 5 = .scalar a.pivot.point.pt.1
  y : s.reg 6 = .scalar a.pivot.point.pt.2

variable {h f : Heap} {a : Anchors} {s : Wide}

private theorem save_runs (rd : Readable s.heap a) (cur : s.reg 0 = .ptr a.pivot.addr) :
    ∃ t, (savePivot.toRoutine 8).Runs s t 27 s.size ∧ t.heap = s.heap ∧
      Saved a (s.reg 9) (bank t) ∧ Loaded a t ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 := by
  obtain ⟨q,lk,lo,hi,_⟩ := rd.node
  let u := (((((s.put 16 a.loLoc).put 17 a.hiLoc).put 18 a.preHull).put 19 a.postHull).put 20
    (optPtr a.pivot.incident)).put 21 (optPtr a.pivot.shortcut)
  let v := ((((u.put 22 (.ptr a.pivot.node)).put 23 (.ptr a.pivot.cache)).put 24
    a.loSearch).put 25 a.hiSearch).put 26 (s.reg 9)
  let t := ((v.put 4 (optPtr a.pivot.base)).put 5 (.scalar a.pivot.point.pt.1)).put 6
    (.scalar a.pivot.point.pt.2)
  have ev : savePivot.exec s = some t := by
    simp +decide [savePivot,Step.seqList,Step.exec,Store.put,cur,rd.loc,Anchors.row,locRow,
      lk,lo,hi,rd.cache,cacheRow,u,v,t]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,?_,?_⟩
  · constructor <;> rfl
  · constructor <;> rfl
  all_goals rfl

theorem retirePivot_runs (part : Split s.heap h f) (rd : Readable h a)
    (cur : s.reg 0 = .ptr a.pivot.addr) :
    ∃ t, retirePivot.Runs s t 35 s.size ∧ Split t.heap (a.rest h) f ∧
      Saved a (s.reg 9) (bank t) ∧ Loaded a t ∧ t.reg 0 = s.reg 1 := by
  obtain ⟨q,lk,lo,hi,tag⟩ := rd.node
  have full : Readable s.heap a := ⟨part.read rd.loc,part.read rd.cache,
    ⟨q,part.read lk,lo,hi,tag⟩,rd.distinct⟩
  obtain ⟨u,run,heap,save,load,head,pkt⟩ := save_runs full cur
  have node : u.reg 22 = .ptr a.pivot.node := save.node
  have cache : u.reg 23 = .ptr a.pivot.cache := save.cache
  have loc := head.trans cur
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  have hn := Finmap.mem_of_lookup_eq_some lk
  have hc := Finmap.mem_erase.mpr ⟨nc,Finmap.mem_of_lookup_eq_some rd.cache⟩
  have hl := Finmap.mem_erase.mpr ⟨cl,Finmap.mem_erase.mpr
    ⟨nl,Finmap.mem_of_lookup_eq_some rd.loc⟩⟩
  let t : Wide := ⟨(u.put 0 (u.reg 1)).reg,a.rest u.heap⟩
  have n := Finmap.mem_of_lookup_eq_some (part.read lk)
  have c := Finmap.mem_of_lookup_eq_some (part.read rd.cache)
  have l := Finmap.mem_of_lookup_eq_some (part.read rd.loc)
  have ev : freePivot.exec u = some t := by
    simp +decide [freePivot,Step.seqList,Step.exec,node,cache,loc,t,Anchors.rest,
      Store.put,heap,n,c,l,nc,nl,cl]
  have free : (freePivot.toRoutine 8).Runs u t 7 u.size := (Step.sound _ _ ev).1
  refine ⟨t,(Routine.seq_runs 8 run free).mono le_rfl (max_le le_rfl run.output_size),
    ?_,?_,⟨load.base,load.x,load.y⟩,pkt⟩
  · change Split (a.rest u.heap) _ _
    rw [heap]
    exact ((part.erase hn).erase hc).erase hl
  exact ⟨save.lo,save.hi,save.pre,save.post,save.incident,save.shortcut,save.node,save.cache,
    save.west,save.east,save.header⟩

end DCH.Unified.Merger.DisjointCoreFront
