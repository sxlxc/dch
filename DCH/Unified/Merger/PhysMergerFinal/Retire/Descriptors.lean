module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Remove
import Mathlib.Tactic

/-! Release the two optional line records, the endpoint records and the queue cell. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


def endpoint (east : Bool) : Step R_tp 10 := .seqList [
  .read (high 0) (if east then 3 else 2) (port 0),.read (port 0) 2 (port 1),.clear (port 2),
  .ifEq (port 1) (port 2) .skip (.free (port 1)),.free (port 0)]

def pop : Step R_tp 10 := .seqList [
  .read (high 0) 9 (port 0),.free (high 0),.copy (port 0) (high 0)]

variable {s : State} {i : ℕ} {row : Row} {d : BoundRec} {stop : Word}

theorem endpoint_runs (east : Bool) (cur : bankRegs s 0 = .ptr i)
    (site : s.heap.lookup i = some row) (field : row (if east then 3 else 2) = .ptr d.addr)
    (lk : s.heap.lookup d.addr = some (boundRow d stop))
    (live : ∀ l ∈ d.line, l.addr ∈ s.heap)
    (nd : (boundIds d).Nodup) :
    ∃ t, ((endpoint east).toRoutine (port 27)).Runs s t 10 s.size ∧
      Deletes s.heap t.heap (boundIds d) ∧ saved t = saved s := by
  have arg : s.reg (high 0) = .ptr i := cur
  have present := Finmap.mem_of_lookup_eq_some lk
  let v := s.put (port 0) (.ptr d.addr)
  cases tag : d.line with
  | none =>
    let u := (v.put (port 1) .nil).put (port 2) .nil
    let t := {u with heap := s.heap.erase d.addr}
    have go : (endpoint east).exec s = some t := by
      simp (disch := apply Fusion.ports;decide)
        [endpoint,Step.exec,Step.seqList,Store.put,arg,site,field,lk,boundRow,tag,
          DCH.Unified.JoinDelete.optPtr,present,t,u,v]
    refine ⟨t,(Step.sound _ _ go).1,?_,?_⟩
    · simpa only [boundIds,tag,Option.map_none,Option.toList_none,List.nil_append] using
        Deletes.erase present
    funext j
    simp [Fusion.reg_saved,t,u,v,Store.put,apart]
  | some line =>
    have ml := live line tag
    have ne : d.addr ≠ line.addr := by
      simp [boundIds,tag] at nd
      exact fun e => nd e.symm
    have after_ : d.addr ∈ s.heap.erase line.addr := Finmap.mem_erase.mpr ⟨ne,present⟩
    let u := (v.put (port 1) (.ptr line.addr)).put (port 2) .nil
    let t := {u with heap := (s.heap.erase line.addr).erase d.addr}
    have go : (endpoint east).exec s = some t := by
      simp (disch := apply Fusion.ports;decide)
        [endpoint,Step.exec,Step.seqList,Store.put,arg,site,field,lk,boundRow,tag,
          DCH.Unified.JoinDelete.optPtr,ml,after_,t,u,v]
    refine ⟨t,(Step.sound _ _ go).1,?_,?_⟩
    · simpa only [boundIds,tag,Option.map_some,Option.toList_some] using
        (Deletes.erase ml).trans (Deletes.erase after_)
    funext j
    simp [Fusion.reg_saved,t,u,v,Store.put,apart]

theorem pop_runs (cur : bankRegs s 0 = .ptr i) (site : s.heap.lookup i = some row) :
    ∃ t, (pop.toRoutine (port 27)).Runs s t 5 s.size ∧
      Deletes s.heap t.heap [i] ∧ bankRegs t 0 = row 9 ∧
      ∀ j ≠ laneReg 0, saved t j = saved s j := by
  let v := (s.put (port 0) (row 9)).put (high 0) (row 9)
  let t := {v with heap := s.heap.erase i}
  have arg : s.reg (slot (laneReg 0)) = .ptr i := cur
  have live := Finmap.mem_of_lookup_eq_some site
  have go : pop.exec s = some t := by
    simp [pop,Step.seqList,Step.exec,high,Store.put,arg,site,live,apart,t,v]
  refine ⟨t,(Step.sound _ _ go).1,Deletes.erase live,?_,?_⟩
  · simp [bankRegs,Fusion.reg_saved,t,v,Store.put,high]
  intro j ne
  have diff : slot j ≠ slot (laneReg 0) := Fusion.slots_ne (mt Fin.ext ne)
  simp [Fusion.reg_saved,t,v,Store.put,high,diff,apart]

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
