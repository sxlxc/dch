module
public import DCH.Unified.Merger.SiteWorklistFast.Fragment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

namespace Inversion

def cursor (s : State) := if s.reg 1 = s.reg 6 then s.reg 5 else s.reg 1
def equality (s : State) := Word.ptr (freshId s)

def residual (b : Bool) (x : Site) (s : State) (is : List Item) (q : ℕ) : Site :=
  let l := if b then s.reg 35 else equality s
  let r := if b then equality s else s.reg 36
  let lo := if b then s.reg 37 else cursor s
  let hi := if b then cursor s else s.reg 38
  ⟨⟨s.reg 32,l,r,lo,hi,false,false,s.reg 0,s.reg 24,s.reg 25⟩,
    values is,fund is q,b && x.leftUsed,(!b) && x.rightUsed⟩

def resumeWires (b : Bool) : Wires :=
  if b then ![32,35,41,37,42,33,33,0,24,25] else ![32,41,36,42,38,33,33,0,24,25]

def align : Micro := .ifEq 1 6 (.copy 5 42) (.copy 1 42)
def resume (b : Bool) : Micro := .seq contactCode (.seq align (write (resumeWires b)))

variable {s : State} {base g f a : Rows 10} {xs ys : List Site} {is : List Item} {q : ℕ}

theorem resume_runs (nil : s.reg 33 = .nil) (out : FastWorklistRep base (s.reg 34) ys g)
    (tail : FastWorklistRep g (s.reg 32) xs f) (tr : SplitterFast.Ready (low s) is q a f)
    (b : Bool) (x : Site) :
    let base' := base.insert (freshId s) (contact s)
    let g' := g.insert (freshId s) (contact s)
    ∃ t, ((resume b).toRoutine 33).Runs s t 52 (s.size+2) ∧
      Tag s t (equality s) (cursor s) ∧ freshId s ∉ base ∧
      FastWorklistRep base' (s.reg 34) ys g' ∧
      FastWorklistRep g' (t.reg 32) (residual b x s is q::xs) t.heap := by
  intro base' g'
  obtain ⟨n,ar,rest,h,d⟩ := record_frame out tail tr
  let y := residual b x s is q
  let u := (record s).put 42 (cursor s)
  let t := putRow u (resumeWires b) y.cell.row
  have stay (j : Fin 48) (h : j ≠ 41) (k : j ≠ 42) (l : j ≠ 47) : u.reg j = s.reg j := by
    simp [u,Store.put,k,record_stable j h l]
  have tag : u.reg 41 = equality s := rfl
  have cur : u.reg 42 = cursor s := rfl
  have ev : (resume b).exec s = some t := by
    have recStep : contactCode.exec s = some (record s) := by
      simp +decide [contactCode,record,Step.exec,write,Step.seqList,contactWires,Store.put,putRow,nil]
      congr 1;funext i;fin_cases i <;> simp [contact]
    have move : align.exec (record s) = some u := by
      simp +decide [align,Step.exec,record_stable,u,cursor]
      split <;> rfl
    rw [resume,Step.exec,recStep,Option.bind_some,Step.exec,move,Option.bind_some]
    apply write_exec (by cases b <;> decide)
    intro i
    cases b <;> fin_cases i <;> simp +decide [resumeWires,SiteRow.row,y,residual,stay,tag,cur,nil,Splitter.bitWord]
  have fresh := FingerTree24Mut.fresh_notMem_heap u.heap
  have own : Owns y a := ⟨q,tr.rep,rfl⟩
  have heap : u.heap = a ∪ f.insert (freshId s) (contact s) := h
  have tp : t.reg 32 = .ptr (freshId u) := by cases b <;> rfl
  refine ⟨t,(Step.sound _ _ ev).1,⟨?_,?_,?_,?_⟩,n,ar,?_⟩
  · cases b <;> exact tag
  · cases b <;> exact cur
  · cases b <;> exact (stay 33 (by decide) (by decide) (by decide)).trans nil
  · intro j lo hi
    cases b <;> simp [t,putRow,resumeWires,Store.put,show j ≠ 32 by omega,
      show j ≠ 47 by omega,stay j (by omega) (by omega) (by omega)]
  rw [tp]
  change FastWorklistRep _ (.ptr (u.heap.keys.sup Nat.succ)) _ (u.heap.insert _ y.cell.row)
  rw [heap] at fresh ⊢
  exact .cons own rest d fresh

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
