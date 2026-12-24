module
public import DCH.Unified.Merger.DisjointCoreWindow.DetectRun
public import DCH.Unified.Merger.DisjointCoreWindow.LateDrop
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

def definitionRow (a : Anchors) : Row :=
  Function.update (Function.update (cached a.pivot) 6 .nil) 7 .nil

def retained (x : Data) (a : Anchors) : Heap :=
  if Uses x a then Finmap.singleton a.pivot.cache (definitionRow a) else ∅

def keepThree : Step 35 10 := .seqList [
  .copy 4 5,.read 16 7 0,.read 0 2 1,.read 0 6 2,.read 0 8 20,.read 0 9 21,
  .read 0 3 22,.read 0 1 23,.read 0 4 3,.const 0 4,
  .free 2,.free 16,.free 0,.write 1 6 8,.write 1 7 8,.copy 30 0,.copy 5 4]

variable {a : Anchors} {u : IncidentRec} {h f : Heap} {s : Wide} {x : Data}

def threeRows (a : Anchors) (u : IncidentRec) (h : Heap) :=
  ((h.erase u.addr).erase a.pivot.node).erase a.pivot.addr

theorem keepThree_exec (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg 16 = .ptr a.pivot.node) (nil : s.reg 8 = .nil) :
    ∃ t, keepThree.exec s = some t ∧
      t.heap = (threeRows a u s.heap).insert a.pivot.cache (definitionRow a) ∧ Dropped a s t := by
  obtain ⟨_,lk,_,_,tag⟩ := rd.node
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  obtain ⟨ni,ci,li⟩ := rd.apart
  let v := (((((s.put 5 (s.reg 4)).put 0 (.ptr a.pivot.addr)).put 1 (.ptr a.pivot.cache)).put 2
    (.ptr u.addr)).put 20 a.preHull).put 21 a.postHull
  let w := (((((v.put 22 a.loLoc).put 23 a.hiLoc).put 3
    (TieBookWrapper.bit a.pivot.side)).put 4 (.scalar 0)).put 0 (s.reg 30)).put 4 (s.reg 4)
  let t : Wide := ⟨w.reg,(threeRows a u s.heap).insert a.pivot.cache (definitionRow a)⟩
  refine ⟨t,?_,rfl,⟨⟨rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl⟩⟩
  · simp +decide [keepThree,Step.seqList,Step.exec,Store.put,node,sp.read lk,tag,sp.read rd.loc,
      pinned,Anchors.row,locRow,v,w,t,threeRows,nl,ni,li,nil,definitionRow,
      Finmap.mem_of_lookup_eq_some (sp.read lk),Finmap.mem_of_lookup_eq_some (sp.read rd.loc),
      Finmap.mem_of_lookup_eq_some (sp.read rd.record),Finmap.lookup_erase_ne cl.symm,
      Finmap.lookup_erase_ne nc,Finmap.lookup_erase_ne ci,sp.read rd.cache,Finmap.insert_insert]
  intro j l r _
  simp [t,w,v,Store.put,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,
    show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 20 by omega,
    show j ≠ 21 by omega,show j ≠ 22 by omega,show j ≠ 23 by omega]

theorem keepThree_split (rd : PivotRows a u h) (sp : Split s.heap h f) (used : Uses x a) :
    Split ((threeRows a u s.heap).insert a.pivot.cache (definitionRow a)) (stripped a u h)
      (retained x a ∪ f) ∧ (retained x a).Disjoint f := by
  obtain ⟨_,lk,_⟩ := rd.node
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  obtain ⟨ni,ci,li⟩ := rd.apart
  have first : Split (threeRows a u s.heap) (threeRows a u h) f :=
    ((sp.erase (Finmap.mem_of_lookup_eq_some rd.record)).erase
      (Finmap.mem_erase.mpr ⟨ni,Finmap.mem_of_lookup_eq_some lk⟩)).erase
      (Finmap.mem_erase.mpr ⟨nl,Finmap.mem_erase.mpr ⟨li,Finmap.mem_of_lookup_eq_some rd.loc⟩⟩)
  have miss : a.pivot.cache ∉ f := sp.sep _ (Finmap.mem_of_lookup_eq_some rd.cache)
  have last := first.insert miss (definitionRow a)
  have eq : stripped a u h = (threeRows a u h).erase a.pivot.cache := Finmap.erase_erase
  have away : a.pivot.cache ∉ stripped a u h := by rw [eq];exact Finmap.notMem_erase_self
  have split : stripped a u h ∪ retained x a =
      (threeRows a u h).insert a.pivot.cache (definitionRow a) := by
    rw [retained,ite_eq_left used]
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = a.pivot.cache
    · subst i;rw [Finmap.lookup_union_right away,Finmap.lookup_singleton_eq,Finmap.lookup_insert]
    rw [Finmap.lookup_union_left_of_not_in (by simpa using e),eq,
      Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  rw [← split] at last
  obtain ⟨l,r⟩ := rows_disjoint_union_left.mp last.sep
  refine ⟨⟨by rw [last.eq,Finmap.union_assoc],rows_disjoint_union_right.mpr ⟨?_,l⟩⟩,r⟩
  intro i m n
  rw [retained,ite_eq_left used,Finmap.mem_singleton] at n
  exact away (n ▸ m)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
