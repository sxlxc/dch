module
public import DCH.Unified.Merger.DisjointCoreWindow.EarlyMark
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open FingerTree24Mut (Step)
open InitLane (Wide)
open TaggedLane SymbolicApply

def late : Step 35 10 := .seq (.copy 4 5) (.seq dropFour (.copy 5 4))
def lateDrop : Routine R_win 10 := ((late.toRoutine 8).bank 89).bank spare

variable {a : Anchors} {u : IncidentRec} {h f k g : Heap}

structure Dropped (a : Anchors) (s t : Wide) : Prop where
  ports : SavedPorts a s t
  tail : t.reg 4 = s.reg 4
  nil : t.reg 8 = s.reg 8
  head : t.reg 34 = s.reg 34

theorem late_runs {s : Wide} (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg 16 = .ptr a.pivot.node) :
    ∃ t, (late.toRoutine 8).Runs s t 31 s.size ∧ Split t.heap (stripped a u h) f ∧
      Dropped a s t := by
  obtain ⟨_,lk,_,_,tag⟩ := rd.node
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  obtain ⟨ni,ci,li⟩ := rd.apart
  let v := (((((s.put 5 (s.reg 4)).put 0 (.ptr a.pivot.addr)).put 1 (.ptr a.pivot.cache)).put 2
    (.ptr u.addr)).put 20 a.preHull).put 21 a.postHull
  let w := (((((v.put 22 a.loLoc).put 23 a.hiLoc).put 3
    (TieBookWrapper.bit a.pivot.side)).put 4 (.scalar 0)).put 0 (s.reg 30)).put 4 (s.reg 4)
  let t : Wide := ⟨w.reg,stripped a u s.heap⟩
  have ev : late.exec s = some t := by
    simp +decide [late,dropFour,Step.seqList,Step.exec,Store.put,node,sp.read lk,tag,sp.read rd.loc,
      pinned,Anchors.row,locRow,v,w,t,stripped,Anchors.rest,nc,nl,cl,ni,ci,li,
      Finmap.mem_of_lookup_eq_some (sp.read lk),Finmap.mem_of_lookup_eq_some (sp.read rd.loc),
      Finmap.mem_of_lookup_eq_some (sp.read rd.cache),Finmap.mem_of_lookup_eq_some (sp.read rd.record)]
  refine ⟨t,(Step.sound _ _ ev).1,?_,⟨⟨rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl⟩⟩
  · exact (((sp.erase (Finmap.mem_of_lookup_eq_some rd.record)).erase
      (Finmap.mem_erase.mpr ⟨ni,Finmap.mem_of_lookup_eq_some lk⟩)).erase
      (Finmap.mem_erase.mpr ⟨nc,Finmap.mem_erase.mpr ⟨ci,Finmap.mem_of_lookup_eq_some rd.cache⟩⟩)).erase
      (Finmap.mem_erase.mpr ⟨cl,Finmap.mem_erase.mpr ⟨nl,Finmap.mem_erase.mpr
        ⟨li,Finmap.mem_of_lookup_eq_some rd.loc⟩⟩⟩)
  intro j l r _
  simp [t,w,v,Store.put,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,
    show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 20 by omega,
    show j ≠ 21 by omega,show j ≠ 22 by omega,show j ≠ 23 by omega]

theorem Dropped.ends {s t : Wide} {ls ns : List ℕ} {e : Option Endpoints}
    (drop : Dropped a s t) (sp : Split s.heap k h) (part : Split t.heap k g)
    (start : Ends s k ls ns e) : Ends t k ls ns e := by
  cases start with
  | empty top => exact .empty (drop.head.trans top)
  | segment ready inside l r lo hi =>
    obtain ⟨hd,tl,⟨_,lk,ptr⟩,_,rd,last⟩ := ready
    exact .segment ⟨drop.head.trans hd,drop.tail.trans tl,
      ⟨_,part.read (unframe sp lk (sp.sep _ inside.2.2.1)),ptr⟩,
      _,part.read (unframe sp rd (sp.sep _ inside.2.1)),last⟩ inside l r lo hi

theorem lateDrop_runs {s : Store R_win 10} (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg (win 16) = .ptr a.pivot.node) :
    ∃ t, lateDrop.Runs s t 31 s.size ∧ Split t.heap (stripped a u h) f ∧
      Dropped a (mainBank s) (mainBank t) ∧ (detailBank t).reg = (detailBank s).reg ∧
      t.reg (markBank centerAliveReg) = s.reg (markBank centerAliveReg) := by
  obtain ⟨y,go,out,drop⟩ := late_runs (s:=mainBank s) rd sp node
  let extra := (detailBank s).reg
  have run := (late.toRoutine 8).bank_runs extra go
  rw [show (mainBank s).extend extra = windowBank s from Store.extend_base (R:=35) (K:=89) _] at run
  let ext := s.extra (R:=124) (K:=spare)
  have call := ((late.toRoutine 8).bank 89).bank_runs ext run
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  refine ⟨_,call,out,?_,?_,?_⟩
  · unfold mainBank leftStore windowBank
    rw [Store.base_extend,Store.base_extend];exact drop
  · unfold detailBank rightStore windowBank
    rw [Store.base_extend]
    funext i
    exact MergerBands.Banks.right_reg y.reg extra y.heap i
  change ((y.extend extra).extend ext).reg (Fin.natAdd 124 (Fin.castLE mark_room centerAliveReg)) = _
  simp only [Store.extend,Fin.addCases_right]
  rfl

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
