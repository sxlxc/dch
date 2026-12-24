module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitLog
public import DCH.Unified.Merger.FingerTree24Mut.Core
import Mathlib.Tactic

/-! Read a single established endpoint and follow either kind of reverse-hit edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
open PointerMachine DisjointCore DCH.Unified.JoinDelete
open TieBookWrapper (Heap bit)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def Reach (index : Loc → ℕ) (g : Heap) (e : BoundRec) : Prop :=
  g.lookup e.addr = some (boundRow e) ∧
    (e.kind = .established → ∃ r, g.lookup e.vertex.addr = some r ∧ r 6 = .ptr (index e.vertex)) ∧
    (e.kind = .established → ∀ l ∈ e.line, g.lookup l.addr = some (lineRow l) ∧
      (l.hitB.isSome → l.route = none →
        ∃ v ∈ l.hitA, (∃ r, g.lookup v.cache = some r ∧ r 6 = .ptr v.addr) ∧
          ∃ row, g.lookup v.addr = some row ∧ row 6 = .ptr (index v)))

abbrev Cell := Fin 9 → Word
def result (r : Cell) : Triple × Triple := ((r 0,r 1,r 2),(r 4,r 5,r 6))

def empty : Step 9 10 := .seqList [.clear 0,.clear 1,.clear 2]

def leaf : Step 9 10 :=
  .seqList [.read 6 4 1,
    .ifEq 1 3 (.seqList [.read 6 2 8,.read 8 6 8,.read 8 6 1,.const 0 2]) (.const 1 2)]

def stroke : Step 9 10 := .seqList [.read 6 3 7,.ifEq 7 3 empty leaf]

def idle : Step 9 10 := .seqList [empty,.clear 4,.clear 5,.clear 6]

def probe : Step 9 10 :=
  .ifEq 0 3 idle
    (.seqList [.const 2 4,.read 1 0 5,.ifEq 4 5
      (.seqList [.copy 0 4,.read 1 4 5,.read 5 6 5,.read 1 2 6,.ifEq 6 3 empty stroke,.clear 6]) idle])

variable {g : Heap} {index : Loc → ℕ} {r : Cell} {z : SiteData} {e : BoundRec} {active : Bool}

theorem probe_exec
    (zero : r 3 = .nil)
    (sender : r 0 = if active then .ptr z.addr else .nil)
    (guard : active → r 1 = .ptr e.addr)
    (ok : active → Reach index g e) :
    ∃ t, probe.exec ⟨r,g⟩ = some ⟨t,g⟩ ∧ result t = (side index active z e,origin index active z e) := by
  by_cases a : active
  case neg =>
    simp [probe,idle,empty,Step.exec,Step.seqList,sender,a,zero,Store.put]
    simp [result,origin,side,blank]
  have b := (ok a).1
  have s : r 0 = .ptr z.addr := by simp [sender,a]
  have t := guard a
  by_cases est : e.kind = .established
  case neg =>
    have neq : (2 : ℝ) ≠ e.kind.code := by cases h : e.kind <;> norm_num [Kind.code]; contradiction
    simp [probe,idle,empty,Step.exec,Step.seqList,Store.put,s,t,zero,b,boundRow,neq]
    simp [result,origin,side,blank,a,hit,est]
  obtain ⟨raw,source,incident⟩ := (ok a).2.1 est
  cases line : e.line with
  | none =>
    simp [probe,empty,Step.exec,Step.seqList,Store.put,s,t,zero,b,boundRow,source,incident,line,est,Kind.code,optPtr]
    simp [result,origin,side,blank,a,hit,est,line]
  | some l =>
    obtain ⟨read,valid⟩ := (ok a).2.2 est l line
    cases end_ : l.hitB with
    | none =>
      simp [probe,stroke,empty,Step.exec,Step.seqList,Store.put,s,t,zero,b,boundRow,source,incident,line,est,
        Kind.code,optPtr,read,lineRow,end_]
      simp [result,origin,side,blank,a,hit,est,line,end_]
    | some w =>
      cases route : l.route with
      | some i =>
        simp [probe,stroke,leaf,Step.exec,Step.seqList,Store.put,s,t,zero,b,boundRow,source,incident,line,est,
          Kind.code,optPtr,read,lineRow,end_,route]
        simp [result,origin,side,a,hit,est,line,end_,route,s,bit]
      | none =>
        obtain ⟨v,mem,⟨cache,view,back⟩,row,found,key⟩ := valid (by simp [end_]) route
        change l.hitA = some v at mem
        simp [probe,stroke,leaf,Step.exec,Step.seqList,Store.put,s,t,zero,b,boundRow,source,incident,line,est,
          Kind.code,optPtr,read,lineRow,end_,route,mem,view,back,found,key]
        simp [result,origin,side,a,hit,est,line,end_,route,mem,s,bit]

theorem probe_runs (zero : r 3 = .nil)
    (sender : r 0 = if active then .ptr z.addr else .nil)
    (guard : active → r 1 = .ptr e.addr)
    (ok : active → Reach index g e) :
    ∃ t, (probe.toRoutine 3).Runs ⟨r,g⟩ ⟨t,g⟩ 32 g.keys.card ∧
      result t = (side index active z e,origin index active z e) := by
  obtain ⟨t,step,answer⟩ := probe_exec zero sender guard ok
  exact ⟨_,(Step.sound _ 3 step).1.mono (by decide) le_rfl,answer⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
