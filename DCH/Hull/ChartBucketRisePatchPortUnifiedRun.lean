module

public import DCH.Hull.ChartBucketRisePatchPortUnifiedEntry
public import DCH.Hull.ChartBucketRenewCommand
import Mathlib.Tactic

/-! The program tests its physical root, installs every required endpoint and commits the transaction. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys hiding Report
open Growth.Epoch (slot slot_ne)
open Growth.Epoch.Journal (Driver State one)
open Merger.Physical.BridgeCode (Script Atom ops)
open Batch (atExtra Extras)
open scoped Classical

variable {K : ℕ} {c : Config} {idx : Epoch} {q own frame after : Rows 6} {fb : Row} {m b : Fleet}
    {ids : List ℕ} {ticket : Point→ℕ} {N M k : ℕ} {rs : List Report}
    {tree : Sentinels.Symbolic.Tree (k+1)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j : ℕ}



open Kinetic (degree)
open Seek.Up.Flat (Local Retained)
open Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort
  (degreeSlot Allows bill amount capacity)
open Sentinels.Symbolic (endpoints)
variable {post : Config} {e : Extras} {time : ℕ} {s t : Work K}
local notation "IP" => Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published

namespace Unified
open Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort (firstPublish firstPublish_runs)
variable {h : Rows 6} {w : Word} {r : Report}


set_option maxRecDepth 4096 in
theorem run_exec (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (s : Work K) (zero : s.reg (port 0)=.nil)
    (old : Available c m s.heap frame idx fb q (s.extra (operand K 2)))
    (root_ : s.extra (operand K 1)=c.root)
    (lines : Packet.LineStack c q (s.reg (port 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (port 4)) rs)
    (logical : Stream.Legal c idx ids ticket rs)
    (room : Accepts c idx rs)
    (degree_ : s.extra (degreeLane K)=.scalar ((degree c.exponent:ℕ):ℝ)) (onSplit : Local) :
    ∃t post b e time,(run onSplit K).Runs s t (amount N M c idx rs time+6)
        (capacity c idx frame s.size ids rs) ∧ Preserved s t ∧
      t.extra (degreeLane K)=s.extra (degreeLane K) ∧
      IP N M c post idx q frame fb ids ticket rs m b e (localStore (launch s)) (localStore t) time := by
  cases old with
  | resume before =>
    obtain ⟨test_,live⟩ := test_warm root_ zero before
    rw [Accepts,ite_eq_right live] at room
    obtain ⟨t,post,b,e,time,call,done⟩ :=
      program_runs limit compareTime large s before root_ lines born logical room degree_ onSplit
    have all_ := Routine.branch_runs (P:=invoke K (firstPublish onSplit))
      (Q:=program onSplit K) test_ call
    exact ⟨t,post,b,e,time,all_.mono le_rfl (max_le call.input_size le_rfl),done⟩
  | initial heap dis archive empty unused blank =>
    have test_ := test_cold root_ zero archive empty
    rw [Accepts,ite_eq_left empty] at room
    obtain ⟨r,tail,rfl,room⟩ := room
    obtain ⟨packet,gone,_,_⟩ := routed s
    rw [←packet] at born
    rw [←gone] at lines
    obtain ⟨dst,post,b,e,time,go,done⟩ :=
      firstPublish_runs limit compareTime large (s₁:=localStore (launch s))
        heap dis archive empty unused blank logical born room ((launch_degree s).trans degree_)
        onSplit lines
    obtain ⟨t,call,eq,keep⟩ := invoke_runs s go
    subst dst
    have all_ := Routine.branch_runs (P:=invoke K (firstPublish onSplit))
      (Q:=program onSplit K) test_ call
    exact ⟨t,post,b,e,time,all_.mono le_rfl (max_le call.input_size le_rfl),
      keep,done.degree_.trans (launch_degree s),done⟩

end Unified

end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
