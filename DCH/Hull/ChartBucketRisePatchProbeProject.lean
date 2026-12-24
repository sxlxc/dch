module

public import DCH.Hull.ChartBucketRisePatchProbeCommand
import Mathlib.Tactic

/-! The original ticket code operates on a projection that drops only the added scratch bank. All low registers and all caller registers keep their old meanings. -/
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

variable {src dst : Wide K} {extra e₀ : Fin width_→Word}


open Perturb Filter
variable {src₀ dst₀ : Mem}


def loc (K : ℕ) : Fin (width+K) ↪ Fin (width+W K) where
  toFun := Fin.addCases (motive:=fun _ => Fin (width+W K)) (Fin.castAdd (W K)) callerLane
  inj' := by
    intro a b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;>
      simp only [Fin.addCases_left,Fin.addCases_right] <;>
      intro eq <;> have same := congrArg Fin.val eq <;>
      simp [callerLane] at same <;>
      first | exact congrArg _ (Fin.ext same) | omega

def regs (K : ℕ) : Fin (9+(width+K)) ↪ Fin (9+(width+W K)) where
  toFun := Fin.addCases (motive:=fun _ => Fin (9+(width+W K))) port (fun i => slot (loc K i))
  inj' := by
    intro a b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;>
      simp only [Fin.addCases_left,Fin.addCases_right] <;> intro eq
    · have same := congrArg Fin.val eq
      simp [port] at same
      exact congrArg _ (Fin.ext same)
    · exact False.elim (slot_ne _ _ eq.symm)
    · exact False.elim (slot_ne _ _ eq)
    · have same := congrArg Fin.val eq
      simp [slot] at same
      exact congrArg _ ((loc K).injective (Fin.ext same))

def project (s : Wide K) : Work K := RegisterMap.gather (regs K) s

@[simp] theorem public_port (s : Wide K) (i : Fin 9) :
    (project s).reg (port i)=s.reg (port i) := by
  change s.reg (regs K (Fin.castAdd (width+K) i))=_
  simp [regs]

@[simp] theorem active (s : Wide K) (i : Fin width) :
    (project s).extra (Fin.castAdd K i)=s.extra (Fin.castAdd (W K) i) := by
  change s.reg (regs K (Fin.natAdd 9 (Fin.castAdd K i)))=_
  simp [regs,loc];rfl

@[simp] theorem caller (s : Wide K) (i : Fin K) :
    (project s).extra (Fin.natAdd width i)=s.extra (callerLane i) := by
  change s.reg (regs K (Fin.natAdd 9 (Fin.natAdd width i)))=_
  simp [regs,loc];rfl

theorem Saved.projected (saved : Saved src dst) : Preserved (project src) (project dst) := by
  constructor
  · intro i;rw [public_port,public_port,saved.public_]
  · intro i;rw [Expanded.caller,Expanded.caller,saved.caller]

theorem local_eq (s : Wide K) : localStore (project s)=localStore s := by
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext i
  exact active s i

theorem launch_eq (s : Wide K) : localStore (launch (project s))=localStore (launch s) := by
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext i
  change (launch (project s)).reg (embed K i)=(launch s).reg (embed (W K) i)
  simp [launch,Store.put,public_port,Function.update_apply,W]
  split_ifs <;> first | rfl | exact active s i

end Expanded
end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
