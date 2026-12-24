module

public import DCH.Hull.ChartBucketRisePatchProbePublish
public import DCH.Hull.ChartBucketRisePatchPortInvoke
import Mathlib.Tactic

/-! The split handler borrows its own fixed scratch bank. The caller keeps its entire register bank, including the next command pointer. -/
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



namespace Expanded
open Seek.Up.Flat.Rise (width_)
open Seek.Up.Flat.Rise.Adapter (L Program)
open Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Seek.Up.Flat.Rise.past
local notation "ProbeRate" => Seek.Up.Flat.Rise.Adapter.Probe.rate

abbrev Wide (K : ℕ) := Work (width_+K)
variable {src dst : Wide K} {extra e₀ : Fin width_→Word}


def spareLane (K : ℕ) (i : Fin width_) := Fin.natAdd width (Fin.castAdd K i)
def callerLane (i : Fin K) := Fin.natAdd width (Fin.natAdd width_ i)
def slots (K : ℕ) : Fin L ↪ Fin (9+(width+(width_+K))) where
  toFun i := slot ⟨i.val,by have lt : i.val<width+width_ := i.isLt;omega⟩
  inj' := by
    intro x y eq
    have same := congrArg Fin.val eq
    simp only [slot,Fin.val_natAdd] at same
    exact Fin.ext (Nat.add_left_cancel same)

def temp (s : Wide K) (i : Fin width_) := s.extra (spareLane K i)

theorem gather (s : Wide K) :
    RegisterMap.gather (slots K) s=(localStore s).extend (temp s) := by
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext j
  refine Fin.addCases (m:=width) (n:=width_) (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.addCases_left,Fin.addCases_right] <;> rfl

theorem not_public (i : Fin L) (j : Fin 9) : slots K i≠port j := slot_ne _ _

theorem not_caller (i : Fin L) (j : Fin K) : slots K i≠slot (callerLane j) := by
  intro eq
  have same := congrArg Fin.val eq
  have lim : i.val<width+width_ := i.isLt
  simp only [slots,Function.Embedding.coeFn_mk,slot,callerLane,Fin.val_natAdd] at same
  omega

structure Saved (s t : Wide K) : Prop where
  public_ : ∀i : Fin 9,t.reg (port i)=s.reg (port i)
  caller : ∀i : Fin K,t.extra (callerLane i)=s.extra (callerLane i)

def invoke (K : ℕ) (p : Seek.Up.Flat.Rise.Adapter.Program) := Routine.seq (port 0) ((route (width_+K)).code (port 0))
  (RegisterMap.program p (slots K))

theorem invoke_runs (s : Wide K) {p : Seek.Up.Flat.Rise.Adapter.Program} {u : Mem} {time peak : ℕ}
    (run : p.Runs ((localStore (launch s)).extend (temp (launch s))) (u.extend e₀) time peak) :
    ∃t,(invoke K p).Runs s t (time+5) peak ∧ localStore t=u ∧ Saved s t := by
  have begin_ : (route (width_+K)).exec s=some (launch s) := by
    simp [route,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,launch,
      Function.update_of_ne (Ne.symm (outside _ _))]
  let w := launch s
  let t := RegisterMap.store (slots K) w.reg (u.extend e₀)
  rw [←gather] at run
  have call := RegisterMap.runs p (slots K) w.reg run
  rw [show launch s=w from rfl,RegisterMap.store_gather] at call
  have both := Routine.seq_runs (port 0) ((route (width_+K)).sound (port 0) begin_).1 call
  have size : s.size≤peak := run.input_size
  refine ⟨t,both.mono ?_ (by omega),?_,?_,?_⟩
  · change 4+1+time≤time+5;omega
  · have eq : RegisterMap.gather (slots K) t=u.extend e₀ := RegisterMap.gather_store ..
    rw [gather] at eq
    have low := congrArg (fun x => PointerMachine.Store.base (K:=width_) x) eq
    simpa only [Store.base_extend] using low
  · intro i
    have out : t.reg (port i)=w.reg (port i) :=
      RegisterMap.outside (slots K) w.reg (u.extend e₀).reg (fun j => not_public _ _)
    rw [out];simp [w,launch,Store.put,Function.update_of_ne (Ne.symm (outside _ _))]
  · intro i
    change t.reg (slot (callerLane i))=s.reg (slot (callerLane i))
    have out : t.reg (slot (callerLane i))=w.reg (slot (callerLane i)) :=
      RegisterMap.outside (slots K) w.reg (u.extend e₀).reg (fun j => not_caller _ _)
    rw [out];simp [callerLane,w,launch,Store.put,Function.update_of_ne (Ne.symm (saved _ _))]

end Expanded
end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
