module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Advance
import Mathlib.Tactic

/-! A single descending step runs on the current heap and uses only the recorded searches and the saved head pointer. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}
open Refresh (Fate Prepared Working Processed Preserved Active)
open CutList (ClosedSite)
variable {a : Enclosed w t} {post pre prev next : List SiteData}
  {g g' : Heap} {n : ℕ} {y : SiteData} {v : State}

def act (b : Bool) (i : Fin 24) : Machine :=
  ifEq (high 0) (high 15) (.skip _ _) (Refresh.process b i)

def action (b : Bool) (i : Fin 24) : Routine StageWidth 10 :=
  .seq (helper 15) (prepare b i) (RegisterMap.program (act b i) (Banks.right BankSize R_tp))

def workspace (w : Work root I J K G u b flip p xs h f src out) :=
  4 * (w.x.lane (!b)).length + 18
def actRate := Refresh.processRate + 1
def actionRate := prepareTime + 1 + actRate

theorem act_runs (current : Progress a (i.val+1) r post)
    (head : bankRegs (loaded r i) 16 = front ((live w (i.val+1) post).map SiteData.addr))
    (key : atSite r = Seek.target b w.sites[i.val]?) :
    ∃ v k ys, (act b i).Runs (loaded r i) v k (r.size + workspace w) ∧
      Progress a i.val (later r v) ys ∧ bankRegs v 16 = front ((live w i.val ys).map SiteData.addr) ∧
      Charge w k actRate (live w (i.val+1) post) (live w i.val ys) := by
  let s := loaded r i
  have cur : bankRegs s 0 = _ := (loaded_args r i).1.trans key
  have nil : bankRegs s 15 = .nil := (loaded_args r i).2.1
  by_cases empty : Seek.target b w.sites[i.val]? = .nil
  · obtain ⟨after_,progress,same⟩ := current.skip empty
    have eq := (cur.trans empty).trans nil.symm
    have call := ifEq_true (Q:=Refresh.process b i) (x:=high 0) (y:=high 15)
      eq (Routine.skip_runs s)
    exact ⟨s,_,after_,call.mono le_rfl (max_le (Nat.le_add_right ..) (Nat.le_add_right ..)),progress,by rw [same];exact head,
      (paid_const w (show 0+1 ≤ actRate by unfold actRate;omega)).charge same⟩
  obtain ⟨z,entry,mem,ptr⟩ : ∃ z, w.sites[i.val]? = some z ∧ z ∈ stream false w.hist ∧
      atSite r = .ptr z.addr := by
    cases entry : w.sites[i.val]? with
    | none => rw [entry] at empty; exact (empty rfl).elim
    | some z =>
      by_cases hit : Seek.Matches b z
      · rw [entry,Seek.target,ite_eq_left hit] at key
        exact ⟨z,rfl,(a.seek_matches (List.mem_of_getElem? entry)).mp hit,key⟩
      rw [entry,Seek.target,ite_eq_right hit] at empty
      contradiction
  have args := current.book.prepared entry mem ptr
  have active := current.active (s:=s) entry mem rfl
  have ne : s.reg (high 0) ≠ s.reg (high 15) := by
    change bankRegs s 0 ≠ bankRegs s 15
    rw [nil,show bankRegs s 0 = .ptr z.addr from args.cur];simp
  rw [current_rows entry] at head
  obtain ⟨v,k,o,call,res⟩ :=
    Refresh.process_runs a mem active args head entry (expose entry).2.2
  have peak : s.size + 4*z.inner.length + 18 ≤ r.size + workspace w := by
    have len := (a.stationary mem).inner.length_le
    change r.size + _ + _ ≤ _
    unfold workspace
    omega
  refine ⟨v,k+1,o.toList ++ post,(ifEq_false (P:=.skip _ _) ne call).mono le_rfl (max_le (Nat.le_add_right ..) peak),
    current.advance entry mem rfl res,?_,?_⟩
  · rw [live,←List.append_assoc];exact res.head
  rw [current_rows entry,live,←List.append_assoc]
  filter_upwards [res.paid] with τ fee
  intro old new csp
  have := fee old new csp
  rw [actRate,Nat.add_mul,one_mul]
  omega

theorem action_runs (current : Progress a (i.val+1) r post) (scratch : Register) :
    ∃ d v k ys, (action b i).Runs (r.extend scratch) (d.extend v) k (r.size + workspace w) ∧
      Progress a i.val d ys ∧ v (high 16) = front ((live w i.val ys).map SiteData.addr) ∧
      Charge w k actionRate (live w (i.val+1) post) (live w i.val ys) := by
  obtain ⟨d,go,snap,same,_,_,head,_,target⟩ :=
    prepare_runs a current.book current.work.work current.head i scratch
  rw [current.index] at target
  obtain ⟨v,k,ys,call,progress,ptr,fee⟩ := act_runs (current.replace snap same) head target
  have next := Banks.right_runs (a:=d.reg) call
  have size : d.size = r.size := congrArg (fun g : Heap => g.keys.card) same
  rw [size] at next
  have run := Routine.seq_runs (helper 15) go next
  exact ⟨later d v,v.reg,_,ys,run.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),progress,ptr,
    ((paid_const w (le_refl prepareTime)).charge rfl).add fee⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
