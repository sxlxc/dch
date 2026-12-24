module

public import DCH.Hull.ChartBucketRisePatchProbeProject
import Mathlib.Tactic

/-! The wider dispatcher loads precisely the row consumed by the existing ticket proofs. This also transports the erase routine without changing the representation. -/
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


theorem reg_port (i : Fin 9) : regs K (port i)=port i := by
  change regs K (Fin.castAdd (width+K) i)=_
  simp [regs]

theorem reg_cursor (i : Fin K) :
    regs K (slot (Fin.natAdd width i))=slot (callerLane i) := by
  change regs K (Fin.natAdd 9 _)=_
  simp [regs,loc]

theorem put (s : Wide K) (i : Fin (9+(width+K))) (w : Word) :
    project (s.put (regs K i) w)=(project s).put i w := by
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext j
  change Function.update s.reg (regs K i) w (regs K j)=Function.update (project s).reg i w j
  by_cases eq : j=i
  · subst j;rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne (fun same => eq ((regs K).injective same)),Function.update_of_ne eq]
  rfl

theorem put_port (s : Wide K) (i : Fin 9) (w : Word) :
    project (s.put (port i) w)=(project s).put (port i) w := by
  simpa only [reg_port] using put s (port i) w

theorem put_cursor (s : Wide K) (i : Fin K) (w : Word) :
    project (s.put (slot (callerLane i)) w)=(project s).put (slot (Fin.natAdd width i)) w := by
  simpa only [reg_cursor] using put s (slot (Fin.natAdd width i)) w

theorem loaded (s : Wide K) (i : ℕ) (r : Driver.Row)
    {G : Driver (width+K)} {cursor : Fin K}
    (eq : G.cursor=Fin.natAdd width cursor) (erase : Routine (9+(width+W K)) 6) :
    project ((driver cursor erase).loaded s i r)=G.loaded (project s) i r := by
  simp only [Driver.loaded,driver,put_cursor,put_port,eq]

theorem bank_runs {p : Routine (9+(width+K)) 6} {n cap : ℕ}
    (s : Wide K) (run : p.Runs (project s) t n cap) :
    ∃v : Wide K,(RegisterMap.program p (regs K)).Runs s v n cap ∧ project v=t := by
  have go := RegisterMap.runs p (regs K) s.reg run
  unfold project at go
  rw [RegisterMap.store_gather] at go
  exact ⟨_,go,RegisterMap.gather_store ..⟩

theorem port_unchanged (s : Wide K) (i : Fin 7) :
    (project s).extra (operand K i)=s.extra (operand (W K) i) := active _ _

theorem degree_unchanged (s : Wide K) :
    (project s).extra (degreeLane K)=s.extra (degreeLane (W K)) := active _ _

end Expanded
end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
