module
public import DCH.Unified.Merger.DisjointCoreWindow.ReplaceRows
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

open PerturbCmp

def lowerLoc (v : Loc) : Loc := {v with point := ⟨v.point.pt,.demoted⟩}
def lowerAnchors (a : Anchors) := {a with pivot := lowerLoc a.pivot}
def lowerNode (q : Row) := Function.update q 2 (.scalar 2)

def lowerRows (h : Heap) (v : Loc) (q : Row) :=
  (h.insert v.cache (cached (lowerLoc v))).insert v.node (lowerNode q)

def demote : Step 35 10 := .seqList [
  .read 16 7 0,.read 0 2 1,.read 0 8 20,.read 0 9 21,.read 0 3 22,.read 0 1 23,
  .const 2 2,.const 1 3,.write 1 2 2,.write 1 4 3,.write 16 2 2]

variable {s : Wide} {a : Anchors} {u : IncidentRec} {h f : Heap}
  {K : Finset Point} {p : Point} {b : Bool}

theorem lower_cache {v : Loc} (pt : v.point = real K b p) :
    Function.update (Function.update (cached v) 2 (.scalar 2)) 4 (.scalar 1) =
      cached (lowerLoc v) := by
  funext i
  fin_cases i <;> try rfl
  all_goals simp +decide [cached,lowerLoc,cacheRow,pt,real,Tag.code,TieBookWrapper.bit]
  split_ifs <;> rfl

theorem lower_readable (rd : PivotRows a u h) {q : Row} (lk : h.lookup a.pivot.node = some q) :
    PivotRows (lowerAnchors a) u (lowerRows h a.pivot q) := by
  obtain ⟨nc,nl,cl⟩ := rd.distinct
  obtain ⟨ni,ci,_⟩ := rd.apart
  obtain ⟨w,r,lo,hi,tag⟩ := rd.node
  obtain rfl := Option.some.inj (lk.symm.trans r)
  exact ⟨(Finmap.lookup_insert_of_ne _ nl).trans ((Finmap.lookup_insert_of_ne _ cl).trans rd.loc),
    (Finmap.lookup_insert_of_ne _ nc).trans (Finmap.lookup_insert _),
    ⟨lowerNode q,Finmap.lookup_insert _,lo,hi,tag⟩,
    (Finmap.lookup_insert_of_ne _ ni.symm).trans
      ((Finmap.lookup_insert_of_ne _ ci.symm).trans rd.record),rd.distinct,rd.apart⟩

theorem demote_runs (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg 16 = .ptr a.pivot.node) (pt : a.pivot.point = real K b p) :
    ∃ t q, (demote.toRoutine 8).Runs s t 21 s.size ∧ SavedPorts a s t ∧
      h.lookup a.pivot.node = some q ∧ Split t.heap (lowerRows h a.pivot q) f ∧
      PivotRows (lowerAnchors a) u (lowerRows h a.pivot q) ∧ t.heap.keys = s.heap.keys := by
  obtain ⟨q,lk,_,_,tag⟩ := rd.node
  obtain ⟨nc,_,_⟩ := rd.distinct
  let v := (((s.put 0 (.ptr a.pivot.addr)).put 1 (.ptr a.pivot.cache)).put 20 a.preHull).put 21 a.postHull
  let w := (((v.put 22 a.loLoc).put 23 a.hiLoc).put 2 (.scalar 2)).put 3 (.scalar 1)
  let t : Wide := ⟨w.reg,lowerRows s.heap a.pivot q⟩
  have ev : demote.exec s = some t := by
    simp +decide [demote,Step.seqList,Step.exec,Store.put,node,sp.read lk,tag,sp.read rd.loc,
      pinned,Anchors.row,locRow,v,w,t,sp.read rd.cache,lower_cache pt,lowerRows,lowerNode,
      Finmap.lookup_insert_of_ne _ nc.symm]
  have cache := Finmap.mem_of_lookup_eq_some rd.cache
  have src := Finmap.mem_of_lookup_eq_some lk
  refine ⟨t,q,(Step.sound _ _ ev).1,⟨rfl,rfl,rfl,rfl,?_⟩,lk,
    (sp.insert (sp.sep _ cache) _).insert (sp.sep _ src) _,lower_readable rd lk,?_⟩
  · intro j hj k _
    simp [t,w,v,Store.put,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 20 by omega,show j ≠ 21 by omega,
      show j ≠ 22 by omega,show j ≠ 23 by omega]
  change (lowerRows s.heap a.pivot q).keys = _
  rw [lowerRows,keys_insert_eq,keys_insert_eq,
    Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (sp.read rd.cache))),
    Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (sp.read lk)))]

end DCH.Unified.Merger.DisjointCoreWindow
