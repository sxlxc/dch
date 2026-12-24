module
public import DCH.Unified.Merger.SiteWorklistFast.Inverted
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
open SiteWorklist.Inversion (Strip finger order Fixed Checked witness)
namespace Inversion
open PerturbCmp SymbolicApply
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
open FingerTree24Mut (C_pot_del C_del)

def start : Splitter.Micro := .seq SplitterFast.constants (.seq (.const 1 29) (.clear 30))
def walkStepRoutine (b : Bool) := seq (embed (pop.toRoutine 33))
  (seq (embed ((start.toRoutine 27).bank 16)) ((walk b).bank 16))

variable {base : Rows 10} {s : Memory} {x : Site} {xs ys : List Site} {b : Bool}
    {ds : List Strip}

def Inputs (f : Rows 10) (es : Entries) (b : Bool) (ds : List Strip) :=
  ∀ is, values is = es → List.Forall₂ (fun x d => Strip.Stored d f b x) (order b is) ds

/-- The residual tree, including both end fingers, remains in the open
ABI. No pointer to a released tree item is used as a crossing witness. -/
theorem walkStepRoutine_runs (st : Stacks base (view s) (x::xs) ys)
    (mode : x.cell.closed = false) (data : Inputs base x.inner b ds) :
    ∃ t work is zs p q a g f bill,
      (walkStepRoutine b).Runs s t work s.size ∧
      Context (view t) x.cell ∧
      FastWorklistRep base ((view t).reg 34) ys g ∧ FastWorklistRep g ((view t).reg 32) xs f ∧
      SplitterFast.Ready (low (view t)) zs q a f ∧ values is = x.inner ∧
      Walked (low (view t)) .nil (order b is) ds (order b zs) bill ∧
      x.phi = fastSplitter.openPhi x.inner p ∧
      work+walkFund zs q ≤ x.phi + deletionCredit*x.inner.length + SiteWorklist.Ray.fee*bill + deletionCredit + 38 := by
  obtain ⟨null,g,out,rep⟩ := st
  obtain ⟨u,a,f,run,ld,h,d,one,tail,n,o,sz⟩ := pop_runs rep
  obtain ⟨v,go,ev⟩ := embed_runs (s:=s) run
  subst u
  simp only [Owns,mode,Bool.false_eq_true,ite_false] at one
  obtain ⟨p,tr,phi⟩ := one
  have raw : Rep ((low (view v)).reg 0) ((low (view v)).reg 24) ((low (view v)).reg 25)
      x.inner p a := by
    rw [show (low (view v)).reg 0 = _ from ld.root,show (low (view v)).reg 24 = _ from ld.first,
      show (low (view v)).reg 25 = _ from ld.last]; exact tr
  let y := low (view v)
  let z := ((SplitterFast.initialized y).put 29 (.scalar 1)).put 30 .nil
  have init : (start.toRoutine 27).Runs (low (view v)) z 7 (low (view v)).size :=
    (Step.sound _ _ rfl).1
  have prep := Routine.bank_runs _ ((view v).extra (R:=32) (K:=16)) init
  unfold low at prep
  rw [Store.extend_base] at prep
  obtain ⟨w,pre,ew⟩ := embed_runs (s:=v) prep
  have wz : low (view w) = z := by rw [ew,low,Store.base_extend]
  have hz : Rep (z.reg 0) (z.reg 24) (z.reg 25) x.inner p a := raw
  obtain ⟨is,e,opened⟩ := SplitterFast.readyOfRep hz (f:=f) h d rfl rfl
  have inc : Seed.Contains base f := fun i r lk => tail.includes _ _ (out.includes i r lk)
  have info := (data is e).imp (fun _ _ m => Strip.Stored.mono m inc)
  obtain ⟨q',zs,q,owned,k,bill,scan,left,_,trace,charge⟩ :=
    walk_runs opened (b:=b) rfl info (by simp +decide [z,Store.put])
  rw [←wz] at scan
  obtain ⟨t,fin,et,keep⟩ := SiteWorklist.Ray.lift_runs (s:=w) scan
  have size : (view s).size = s.size := rfl
  have le : y.size = (view v).size := rfl
  have val : walkFund is p = x.phi + deletionCredit*x.inner.length := by
    rw [walkFund,fund,e,phi,Splitter.ClosedTree.size_eq e]
  rw [val] at charge
  have eqSize : ((view v).base (R:=32) (K:=16)).size = (view v).size := rfl
  have last : (low (view w)).size = y.size := by rw [wz];rfl
  refine ⟨t,_,is,zs,p,q,owned,g,f,bill,(Routine.seq_runs (bank 33) go
    (Routine.seq_runs (bank 33) pre fin)).mono le_rfl (by omega),?_,?_,?_,?_,e,?_,phi,by omega⟩
  · apply Context.keep _ keep
    rw [ew]
    exact ⟨ld.next,n.trans null,ld.left,ld.right,ld.head,ld.tail,ld.polarity⟩
  · rw [keep 34 (by decide),ew];exact o.symm ▸ out
  · rw [keep 32 (by decide),ew];exact tail
  · rw [et];exact left
  rw [et];exact trace

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
