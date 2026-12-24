module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeClosedCase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Before
open Block
open DisjointCoreCreate.Relabel (Links)
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Block.Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {z : Lookup (3072+M)}


def dispatch (code : CaseRoutine M) (flip b left right : Bool) : Routine (W (3072+M)) 10 :=
  if left || right then code flip b left right else (onHand M b).program b

def OpenCase.program {code : CaseRoutine M} {extra : ℕ} (opened : OpenCase M γ code extra) (pos : 1 ≤ γ) :
    PublishProgram (100+99000) (priceRate 99000 (γ + Before.price * 99100)) where
  action flip _ := Repair.triple flip
  chords := current_chords 99000 (γ + Before.price * 99100)
  reserve := extraSpace (3072+M)
  observer := SavedPins.observe (current_chords 99000 (γ + Before.price * 99100)) M
  record := ((captureSpace (3072+M)).trans (Banks.right 3 _)).trans
    ((Banks.right scratchWidth _).trans (Banks.right 16 _))
  recorded := fun entry => (SavedPins.observed entry).1.1.2
  C := caseSize M extra
  code flip b := Block.choose _ (dispatch code flip b)
  runs := by
    intro D root I K u k h J G side p xs flip f src out mid job a r n events div v y initial final work
      old edit dir pkt memo entry actual held search cap
    obtain ⟨q,opt,heap,elapsed⟩ := cheapest old edit search
    obtain ⟨left,right,west,east,flags⟩ := q.flags actual edit
    have stage : ∃ t m, (dispatch code flip side left right).Runs q.output t m (openPeak q) ∧
        WireInput (caseInvariant γ) D ((caseInvariant γ).pricing.balance I K job.x)
          (ceiling (caseSize M extra)) (n+1+(work+1+(q.time+1+(dispatchFee+m))))
          job (bank t) (Repair.triple flip) := by
      by_cases active : (left || right) = true
      · simp only [dispatch,active,ite_true]
        exact opened q edit dir pkt memo entry actual held search opt cap ⟨active,flags,west,east⟩
      obtain ⟨rfl,rfl⟩ : left = false ∧ right = false := by simpa using active
      obtain ⟨c,input⟩ := surface q actual edit dir pkt entry held search
      exact closed_runs pos input memo opt flags
    obtain ⟨t,m,go,wire⟩ := stage
    have call := Block.choose_runs (code:=dispatch code flip side) q west east go
    have bound := openPeak.limit q cap (show 0 + addSpace ≤ caseSize M extra by
      rw [Nat.zero_add,caseSize];exact Nat.le_add_left ..)
    have total := call.mono le_rfl bound
    rw [elapsed] at wire
    rw [heap] at total
    exact ⟨_,_,total,wire⟩

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
