module
public import DCH.Unified.Merger.DisjointCoreWindow.PivotRows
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

def dropFour : Step 35 10 := .seqList [
  .read 16 7 0,.read 0 2 1,.read 0 6 2,.read 0 8 20,.read 0 9 21,
  .read 0 3 22,.read 0 1 23,.read 0 4 3,.const 0 4,
  .free 2,.free 16,.free 1,.free 0,.copy 30 0]

def stripped (a : Anchors) (u : IncidentRec) (h : Heap) := a.rest (h.erase u.addr)

structure SavedPorts (a : Anchors) (s t : Wide) : Prop where
  pre : t.reg 20 = a.preHull
  post : t.reg 21 = a.postHull
  lo : t.reg 22 = a.loLoc
  hi : t.reg 23 = a.hiLoc
  other : ∀ i : Fin 35, 16 ≤ i.val → i.val < 20 ∨ 24 ≤ i.val → i.val < 34 →
    t.reg i = s.reg i

variable {s : Wide} {a : Anchors} {u : IncidentRec} {h f : Heap}

theorem stripped_size (rd : PivotRows a u h) : (stripped a u h).keys.card + 4 = h.keys.card := by
  obtain ⟨_,lk,_⟩ := rd.node
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  obtain ⟨ni,ci,li⟩ := rd.apart
  have idx := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.record)
  have n := Finset.mem_erase.mpr ⟨ni,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)⟩
  have c := Finset.mem_erase.mpr ⟨nc,Finset.mem_erase.mpr ⟨ci,
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.cache)⟩⟩
  have l := Finset.mem_erase.mpr ⟨cl,Finset.mem_erase.mpr ⟨nl,Finset.mem_erase.mpr ⟨li,
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.loc)⟩⟩⟩
  simp only [stripped,Anchors.rest,Finmap.keys_erase]
  exact (((congrArg (· + 3) (Finset.card_erase_add_one l)).trans
    (congrArg (· + 2) (Finset.card_erase_add_one c))).trans
    (congrArg (· + 1) (Finset.card_erase_add_one n))).trans (Finset.card_erase_add_one idx)

theorem dropFour_runs (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg 16 = .ptr a.pivot.node) :
    ∃ t, (dropFour.toRoutine 8).Runs s t 27 s.size ∧ Split t.heap (stripped a u h) f ∧
      SavedPorts a s t ∧ t.reg 0 = s.reg 30 ∧ t.reg 3 = TieBookWrapper.bit a.pivot.side ∧
      t.reg 4 = .scalar 0 := by
  obtain ⟨_,lk,_,_,tag⟩ := rd.node
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  obtain ⟨ni,ci,li⟩ := rd.apart
  have n := Finmap.mem_of_lookup_eq_some (sp.read lk)
  have c := Finmap.mem_of_lookup_eq_some (sp.read rd.cache)
  have l := Finmap.mem_of_lookup_eq_some (sp.read rd.loc)
  have i := Finmap.mem_of_lookup_eq_some (sp.read rd.record)
  let v := ((((s.put 0 (.ptr a.pivot.addr)).put 1 (.ptr a.pivot.cache)).put 2
    (.ptr u.addr)).put 20 a.preHull).put 21 a.postHull
  let w := ((((v.put 22 a.loLoc).put 23 a.hiLoc).put 3
    (TieBookWrapper.bit a.pivot.side)).put 4 (.scalar 0)).put 0 (s.reg 30)
  let t : Wide := ⟨w.reg,stripped a u s.heap⟩
  have ev : dropFour.exec s = some t := by
    simp +decide [dropFour,Step.seqList,Step.exec,Store.put,node,sp.read lk,tag,sp.read rd.loc,
      pinned,Anchors.row,locRow,v,w,t,stripped,Anchors.rest,i,n,c,l,nc,nl,cl,ni,ci,li]
  refine ⟨t,(Step.sound _ _ ev).1,?_,⟨rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl⟩
  · exact (((sp.erase (Finmap.mem_of_lookup_eq_some rd.record)).erase
      (Finmap.mem_erase.mpr ⟨ni,Finmap.mem_of_lookup_eq_some lk⟩)).erase
      (Finmap.mem_erase.mpr ⟨nc,Finmap.mem_erase.mpr ⟨ci,Finmap.mem_of_lookup_eq_some rd.cache⟩⟩)).erase
      (Finmap.mem_erase.mpr ⟨cl,Finmap.mem_erase.mpr ⟨nl,Finmap.mem_erase.mpr
        ⟨li,Finmap.mem_of_lookup_eq_some rd.loc⟩⟩⟩)
  intro j a b _
  simp [t,w,v,Store.put,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,
    show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 20 by omega,show j ≠ 21 by omega,
    show j ≠ 22 by omega,show j ≠ 23 by omega]

end DCH.Unified.Merger.DisjointCoreWindow
