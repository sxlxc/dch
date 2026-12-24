module
public import DCH.Unified.Merger.DisjointCoreWindow.SideBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open FingerTree24Mut (Step)
open Cursor (keys Published ranges Valid Slice At)
open WindowQueue (Rows)

def start : Step 124 10 := .seqList [
  .copy 1 (slot 32),.clear 0,.clear 1,.clear 2,batch 32]

def routine : Routine R_win 10 := (start.toRoutine 8).bank spare

variable {s t : Store R_win 10} {h g f : Heap} {zs : List SiteData} {table : Bool → Cursor.Ends}

structure Partitioned (s t : Store R_win 10) (h g : Heap) (zs : List SiteData)
    (table : Bool → Cursor.Ends) : Prop where
  keys_eq : g.keys = h.keys
  rows : ∀ d, Published table g (side zs d)
  away : ∀ i ∉ zs.flatMap keys, g.lookup i = h.lookup i
  heads : ∀ d, t.reg (win (head d)) = front ((side zs d).map SiteData.addr)
  saved : t.reg (win 19) = s.reg (win 19)
  hull : t.reg (win 20) = s.reg (win 20) ∧ t.reg (win 21) = s.reg (win 21)
  small : (side zs false).length + (side zs true).length ≤ 32
  unique : ((side zs false ++ side zs true).flatMap keys).Nodup

theorem routine_runs (sp : Split s.heap h f) (pub : Published table h zs)
    (nd : (zs.flatMap keys).Nodup) (small : zs.length ≤ 32)
    (cur : s.reg (win 1) = front (zs.map SiteData.addr)) :
    ∃ t g, routine.Runs s t 1960 s.size ∧ Split t.heap g f ∧ Partitioned s t h g zs table := by
  let v := windowBank s
  let u := (((v.put (slot 32) (v.reg 1)).put 0 .nil).put 1 .nil).put 2 .nil
  obtain ⟨y,g,ev,part,sz,both,away,hd,keep⟩ := batch_exec (s:=u) sp pub nd small le_rfl
    rfl (fun d => by cases d <;> rfl) cur
  have go : start.exec (windowBank s) = some y := ev
  have run := (Step.sound _ 8 go).1
  have cost : start.cost = 1960 := by simp [start,Step.seqList,Step.cost,(budget 32).1]
  have space : start.allocs = 0 := by simp [start,Step.seqList,Step.allocs,(budget 32).2]
  rw [cost,space,Nat.add_zero] at run
  let extra := s.extra (R:=124) (K:=spare)
  have call := (start.toRoutine 8).bank_runs extra run
  rw [show (windowBank s).extend extra = s from Store.extend_base _] at call
  have bank (j : Port) : (y.extend extra).reg (win j) = y.reg j := by simp [win,Store.extend]
  refine ⟨_,g,call,part,sz,both,away,fun d => (bank _).trans (hd d),
    (bank _).trans (keep 19 (by decide) (by decide)),
    ⟨(bank _).trans (keep 20 (by decide) (by decide)),(bank _).trans (keep 21 (by decide) (by decide))⟩,
    by rw [side_card];exact small,by rw [List.flatMap_append];exact disjoint_keys nd⟩

def publishBoth : Routine R_win 10 := .seq (win 8) Cursor.routine routine

theorem publishBoth_runs (sp : Split s.heap h f) (rows : Rows h zs)
    (nd : (zs.flatMap keys).Nodup) (small : zs.length ≤ 32)
    (cur : s.reg (win 1) = front (zs.map SiteData.addr)) :
    ∃ t g, publishBoth.Runs s t 3533 s.size ∧ Split t.heap g f ∧
      Partitioned s t h g zs (ranges (windowBank s)) ∧ t.heap.keys = s.heap.keys := by
  obtain ⟨v,k,first,part,ks,pub,away,keep,_⟩ := Cursor.routine_runs sp cur rows nd small
  obtain ⟨t,g,last,final,out⟩ := routine_runs part pub nd small ((keep 1 (by decide)).trans cur)
  refine ⟨t,g,(Routine.seq_runs (win 8) first last).mono le_rfl (max_le le_rfl first.output_size),
    final,⟨out.keys_eq.trans ks,out.rows,fun i m => (out.away i m).trans (away i m),out.heads,
      out.saved.trans (keep 19 (by decide)),⟨out.hull.1.trans (keep 20 (by decide)),
      out.hull.2.trans (keep 21 (by decide))⟩,out.small,out.unique⟩,?_⟩
  rw [sp.eq,final.eq,Finmap.keys_union,Finmap.keys_union,out.keys_eq,ks]

theorem Partitioned.read {lane : Bool → List Loc} (out : Partitioned s t h g zs table)
    (valid : Valid table lane) (d : Bool) (z : SiteData) (m : z ∈ side zs d) :
    ∃ p q next a b c e, At g z p q next a b c e ∧ Slice (lane (!d)) a b c e := by
  rw [← (uniform m).1]
  exact (out.rows d).read valid m

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
