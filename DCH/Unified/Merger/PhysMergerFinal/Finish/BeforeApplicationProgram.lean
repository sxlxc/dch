module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeApplication
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeApplied
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeSettlement
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeSupplied
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforePublishProgram
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchService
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

def Application.program {look : Bool → Bool → Lookup (3072+M)} (app : Application γ look) :
    PublishProgram (100+99000) (priceRate 99000 (γ + Before.price * 99100)) where
  action flip _ := Repair.triple flip
  chords := current_chords 99000 (γ + Before.price * 99100)
  reserve := extraSpace (3072+M)
  observer := SavedPins.observe (current_chords 99000 (γ + Before.price * 99100)) M
  record := ((captureSpace (3072+M)).trans (Banks.right 3 _)).trans
    ((Banks.right scratchWidth _).trans (Banks.right 16 _))
  recorded := fun entry => (SavedPins.observed entry).1.1.2
  C := allowance look
  code flip b := (look flip b).program b
  runs := by
    intro D root I K u k h J G side p xs flip f src out mid job a r n events div v y initial final work
      old edit dir pkt memo entry actual held search cap
    obtain ⟨q,opt,heap,elapsed⟩ := cheapest old edit search
    obtain ⟨c,input⟩ := surface q actual edit dir pkt entry held search
    obtain ⟨predicted,make⟩ := app q c input opt
    obtain ⟨a'⟩ := Surface.body q input predicted
    obtain ⟨finish,plan⟩ := make a'
    obtain ⟨packet_,eq⟩ := finish.ready plan input (fixed_le look flip side)
    obtain ⟨t,m,go,wire⟩ := packet_.supply q (look flip side) actual edit memo search
    rw [eq,show n+1+(work+1+(q.time+1))+m = n+1+(work+1+(q.time+1+m)) by omega] at wire
    rw [elapsed] at wire
    rw [heap] at go
    exact ⟨_,_,go.mono le_rfl (cap.trans (baseLimit _ _ _ (Nat.zero_le _))),wire⟩

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
