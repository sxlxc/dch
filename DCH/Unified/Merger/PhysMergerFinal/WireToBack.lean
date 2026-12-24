module
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Continuation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.WireToBack
open PointerMachine DCH.Merger DisjointCoreBack MergerBands SpineBack SpineCore
open BackChain (BackChainWidth prepWork legacyLoadWork)
open CrossingWire (WireStore Item wireArgs eventHeap wireCrossingsRoutine)
open GuardWindowBridge.Schedule (Event headE)
open TieBookWrapper (Heap Name delivered)
open DCH.JoinDelete.Physical (Directory)
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

variable {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name}
  {k workFront workTP : ℕ} {f : Heap} {w : SpineBack.Window}
  {es : List Event} {d0 f0 : Heap} {back : Fin BackChainWidth → Word}

/-- Compose the wire pass, the register copies, and the back half on the
same heap. The continuation sees the wire pass's actual output. -/
theorem postTwoPhase_runs (input : CrossingWire.Input es d0 f0)
    (next : ∀ {s d' c ps}, CrossingWire.Output s es d0 f0 d' c ps →
      Nonempty (Continuation d root I K side q L J G flip u u' k workFront workTP f w es s ps back)) :
    ∃ (s : WireStore) (d' c : Heap) (ps : List Item)
      (_ : CrossingWire.Output s es d0 f0 d' c ps)
      (a : Continuation d root I K side q L J G flip u u' k workFront workTP f w es s ps back)
      (t : Store WireToBackWidth 10) (k' : ℕ) (h' : Heap) (workBack : ℕ),
      (postTwoPhaseRoutine flip).Runs (postTwoPhaseStore es d0 f0 back)
        t (wireCost es + routeCost + prepWork a.left a.right + legacyLoadWork + workBack)
        (max ((postTwoPhaseStore es d0 f0 back).size + 5*es.length +
          a.p.left.w.size + a.p.right.w.size) (a.p.size + (delivered I J q).length)) ∧
      t.reg ⟨9, by have := room; omega⟩ = .ptr root ∧ SpineCoreRep d root J G u' k' h' ∧
      SpineBack.Output flip d I J G q u' t.heap h' f (t.reg ⟨0, by have := room; omega⟩) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      workFront + workTP + workBack + k' ≤ k + C_back * units I J L ∧
      workFront + (workTP + a.phaseExtra) + workBack + k' ≤ k + C_back * units I J L ∧
      wireCost es + routeCost + prepWork a.left a.right + legacyLoadWork ≤ legacyWirePrepLoadBound es.length a.p := by
  obtain ⟨s,d',c,ps,wire,out⟩ := CrossingWire.wireCrossings_runs input
  obtain ⟨a⟩ := next out
  have first := Banks.right_runs (a:=back) (q:=wireCrossingsRoutine) wire
  have route := routeWireToBack_runs s back _ a.preloaded
    (routedLegacyBackInput (w:=w) a.left a.right a.spine.saved a.west a.east a.regs a.dst out
      (a.boxes out) a.westOrder a.eastOrder)
  obtain ⟨b,k',h',workBack,run,dir,rep,ret,stable,paid,_⟩ :=
    BackChain.backHalf_runs a.left a.right a.leftPlan a.rightPlan a.west a.east a.westReady
      a.eastReady a.staged a.spine a.regs
      (Function.update a.dst.bridge ownerHead (boxHead a.p.jobs)) a.dst.west a.dst.east
      (Function.update a.dst.hull walkHead (boxHead a.p.jobs)) a.dst.refresh
  have last := (BackChain.backHalfRoutine flip).bank_runs s.reg run
  have sz : s.size ≤ (postTwoPhaseStore es d0 f0 back).size + 5*es.length := wire.output_size
  have main := Routine.seq_runs (wirePort 8) first (Routine.seq_runs (wirePort 8) route last)
  refine ⟨s,d',c,ps,out,a,Banks.store b.reg s.reg b.heap,k',h',workBack,?_,?_,rep,?_,stable,by omega,paid,
    legacyWirePrepLoad_linear a.left a.right es a.leftPlan a.rightPlan⟩
  · exact main.mono (by unfold routeCost wireCost; omega) (by
      change max ((postTwoPhaseStore es d0 f0 back).size + 5*es.length)
        (max s.size (max (s.size + a.p.left.w.size + a.p.right.w.size)
          (a.p.size + (delivered I J q).length))) ≤ _
      omega)
  · exact (Banks.left_reg b.reg s.reg b.heap (⟨9, by have := BackChain.room; omega⟩)).trans dir
  · have word : (Banks.store b.reg s.reg b.heap).reg ⟨0, by have := room; omega⟩ =
        b.reg ⟨0, by have := BackChain.room; omega⟩ :=
      Banks.left_reg b.reg s.reg b.heap ⟨0, by have := BackChain.room; omega⟩
    rw [word]
    simpa only [Banks.store, Store.extend] using ret

#print axioms postTwoPhase_runs
#print axioms withWirePrepLoad
#print axioms freshSites_of_crossingWire

end DCH.Unified.Merger.PhysMergerFinal.WireToBack
