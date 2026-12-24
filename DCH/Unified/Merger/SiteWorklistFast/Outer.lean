module
public import DCH.Unified.Merger.SiteWorklistFast.Boundary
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
open SiteWorklist.Inversion (Strip field finger order Fixed front_eq Scanned prepare outer rest_chain
  Checked test test_runs skip witness)
namespace Inversion
open PerturbCmp SymbolicApply
open Splitter.ClosedTree (Run lifted liftCode)
variable {s t : Splitter.Mem} {xs : List Item} {p : ℕ} {h f g : Rows 10}
    {d : Strip} {b : Bool} {x : Item}


theorem head {ys : List Item} (tree : SplitterFast.Ready s xs p h f)
    (ord : order b xs = x::ys) :
    s.reg (finger b) = .ptr x.addr ∧ x ∈ xs := by
  cases b
  · simp only [order,Bool.false_eq_true,ite_false] at ord
    subst xs;exact ⟨tree.left,.head _⟩
  simp only [order,ite_true] at ord
  have e := congrArg List.reverse ord
  simp only [List.reverse_reverse,List.reverse_cons] at e
  subst xs
  exact ⟨by simp [finger,tree.right,lastPtr,List.getLast?_append,FingerTree24Mut.optPtr],by simp⟩


theorem keepTree (k : Fixed s t) (a : SplitterFast.Ready s xs p h f) :
    SplitterFast.Ready t xs p h f := by
  refine ⟨?_,k.heap.trans a.heap,a.disj,?_,?_,?_,?_⟩
  · rw [k.same 0 (by decide)];exact a.shape
  · exact (k.same _ (by decide)).trans a.left
  · exact (k.same _ (by decide)).trans a.right
  · exact (k.same _ (by decide)).trans a.null
  exact (k.same _ (by decide)).trans a.unit


theorem outer_runs (tree : SplitterFast.Ready s xs p h f) (ord : order b xs = x::ys)
    (store : d.Stored s.heap b x) (go : s.reg 29 ≠ .nil) :
    ∃ t, Run (outer b) s t (SiteWorklist.Ray.fee*d.paid+13) s.size ∧ Scanned s t x d := by
  obtain ⟨ptr,mem⟩ := head tree ord
  obtain ⟨row,lk,_,pay⟩ := tree.lookup mem
  change row 9 = x.payload at pay
  obtain ⟨_,ch,i,r,j,u,ip,rd,jp,read,start,stop,ln⟩ := store
  let a := (((((s.put 6 x.payload).put 7 (.ptr j)).put 1 (SiteWorklist.Ray.front d.stop d.outer)).put
    5 d.stop).put 4 (u (if b then 5 else 4))).put 3 .nil
  have ev : (prepare b).exec s = some a := by
    simp +decide [prepare,Step.seqList,Step.exec,Store.put,a,ptr,lk,pay,ip,rd,jp,read,start,stop]
  have run : ((prepare b).toRoutine 27).Runs s a 11 s.size := (Step.sound _ _ ev).1
  have line : MergerReplace.Probe.Line a.heap (a.reg 4) d.incoming := by
    rw [show a.reg 4 = _ from (show a.reg 4 = u (if b then 5 else 4) from rfl)]
    exact ln
  obtain ⟨t,scan,⟨heap,k⟩,cur,prev,nil⟩ := SiteWorklist.Ray.scan_runs (s:=a) ch rfl line rfl tree.null go
  have sz : a.size = s.size := rfl
  refine ⟨t,((lifted run).seq scan).mono (by unfold Strip.paid Strip.rest;omega)
    (by omega),⟨⟨heap,?_⟩,k 6 (by decide) (by decide) (by decide) (by decide),?_,cur,prev,nil⟩⟩
  · intro i hi
    rw [k i (by omega) (by omega) (by omega) (by omega)]
    simp [a,Store.put,show i ≠ 1 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,
      show i ≠ 5 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega]
  rw [cur,k 5 (by decide) (by decide) (by decide) (by decide)]
  exact front_eq (rest_chain ch _)

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
