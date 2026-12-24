module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Put
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Program
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginPurge
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Routing
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedHull
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DetachHull
public import DCH.Unified.Merger.PhysMergerFinal.Selective.ViewRefresh
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Service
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
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Shorten (commitBoth commitTime)
open BackChain (BackChainWidth)
open WireToBack (WireToBackWidth wirePort routeWireToBack)

namespace Repair
abbrev WordCount := 8+8
def slot : Fin WordCount ↪ Fin R_core :=
  ⟨Fin.castLE (by unfold R_core WordCount;omega),fun _ _ h => by have e := congrArg Fin.val h; exact Fin.ext e⟩

def tape (l r : Tip.Register) := (Banks.store l r (∅ : Heap)).reg
def memo (ls rs : Tip.Register) := RegisterMap.words slot (fun _ => .nil) (tape ls rs)

def Executed (regs : Fin R_core → Word) (g h : Heap) : Prop :=
  commitBoth.Runs ⟨regs ∘ slot,g⟩ ⟨regs ∘ slot,h⟩ commitTime g.keys.card

def Transition (flip : Bool) (pre : ℕ) (regs : Fin R_core → Word) (g h : Heap) : Prop :=
  ∃ k i, Executed regs g k ∧ (flip = true → Hull.Field k pre 9 (.ptr i) ∧ i ∈ k) ∧
    h = detached flip i k

theorem exec {ls rs : Tip.Register} {g h : Heap}
    (go : commitBoth.Runs (Banks.store ls rs g) (Banks.store ls rs h) commitTime g.keys.card) :
    Executed (memo ls rs) g h := by
  have eq : memo ls rs ∘ slot = tape ls rs := funext (RegisterMap.inside slot (fun _ => .nil) (tape ls rs))
  unfold Executed
  rw [eq];exact go

def updateCore := RegisterMap.program commitBoth slot

theorem executeCore {regs : Fin R_core → Word} {g h : Heap}
    (run : Executed regs g h) :
    updateCore.Runs ⟨regs,g⟩ ⟨regs,h⟩ commitTime g.keys.card := by
  have go := RegisterMap.runs _ slot regs run
  have e (heap : Heap) :
      RegisterMap.store slot regs (⟨regs ∘ slot,heap⟩ : Store WordCount 10) = ⟨regs,heap⟩ :=
    RegisterMap.store_gather slot ⟨regs,heap⟩
  rw [e,e] at go
  exact go

theorem room : 128 ≤ R_core := by
  unfold R_core
  have sp : 93 ≤ DisjointCore.spare := by
    unfold DisjointCore.spare
    apply le_trans _ (MergerReplace.allowance _).property
    unfold PointerBridgeSearch.PtrRegs SymbolicBridgeSearch.DirRegs CertRefine.Color.R
      SymbolicApply.ApplyRegs SymbolicApply.MarkRegs SymbolicCreate.CreateRegs SymbolicCreate.GuardRegs
    omega
  omega

def patchSlot : Fin (80+32) ↪ Fin R_core :=
  ⟨fun i => ⟨16 + i.val,by have := room; omega⟩, fun _ _ e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

theorem patches (i : Fin WordCount) (j : Fin (80+32)) : patchSlot j ≠ slot i := by
  intro h
  have e := congrArg Fin.val h
  change 16 + j.val = i.val at e
  have : i.val < 16 := i.isLt
  omega


abbrev Journal := Fin (80+32) → Word
def cuts (log : Journal) : CutUndo.Regs := log ∘ Fin.castAdd 32
def words (log : Journal) : Fin 32 → Word := log ∘ Fin.natAdd 80
def suppress (log : Journal) (west east : Word) : Journal :=
  Function.update (Function.update log 1 west) 2 east

theorem cuts_suppress (log : Journal) (west east : Word) :
    cuts (suppress log west east) = CutUndo.suppress (cuts log) west east := by
  funext i
  have h (j : Fin 80) : Fin.castAdd 32 i = Fin.castAdd 32 j ↔ i = j :=
    (Fin.castAddEmb 32).injective.eq_iff
  have a : Fin.castAdd 32 i = 1 ↔ i = 1 := h 1
  have b : Fin.castAdd 32 i = 2 ↔ i = 2 := h 2
  simp only [cuts,suppress,CutUndo.suppress,Function.comp_apply,Function.update_apply,a,b]

theorem words_suppress (log : Journal) (west east : Word) :
    words (suppress log west east) = words log := by
  funext i
  have a : Fin.natAdd 80 i ≠ 1 := by simp [Fin.ext_iff];omega
  have b : Fin.natAdd 80 i ≠ 2 := by simp [Fin.ext_iff];omega
  simp [words,suppress,a,b]

def withLog (ls rs : Tip.Register) (log : Journal) :=
  RegisterMap.words patchSlot (memo ls rs) (suppress log (ls 5) (rs 5))

theorem recorded (ls rs : Tip.Register) (log : Journal) :
    withLog ls rs log ∘ patchSlot = suppress log (ls 5) (rs 5) :=
  funext (RegisterMap.inside patchSlot _ _)

theorem unchanged (ls rs : Tip.Register) (log : Journal) :
    withLog ls rs log ∘ slot = memo ls rs ∘ slot :=
  funext fun i => RegisterMap.outside patchSlot _ _ (patches i)

def captureSlot := (Banks.right 80 32).trans patchSlot

def patched := Banks.join Cost.repairPatched renewShortcutsCoreRoutine
  (Fin.castAdd _ (Fin.castAdd _ 8))

def first : Routine R_back 10 :=
  RegisterMap.program patched (Put.map BridgeWidth CutWidth 64 32 captureSlot)
def erase : Routine R_back 10 :=
  (RegisterMap.program (CutUndo.scrub.bank 32) patchSlot).bank Total
def last : Routine R_back 10 :=
  RegisterMap.program ((RegisterMap.program spliceSitesCoreRoutine
    (Banks.right (BridgeWidth+CutWidth) 64)).bank 32) (Banks.right R_core Total)
def sweepSlot : Fin 80 ↪ Fin R_core :=
  ⟨fun i => ⟨4224 + i.val, by
    unfold R_core DisjointCore.spare
    have h := (MergerReplace.allowance (predicateBank + PointerBridgeSearch.PtrRegs +
      SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R)).property
    unfold predicateBank at h ⊢
    omega⟩, fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

theorem sweep_patch (i : Fin 80) (j : Fin (80+32)) : patchSlot j ≠ sweepSlot i := by
  intro eq
  have k := congrArg Fin.val eq
  change 16+j.val = 4224+i.val at k
  omega

theorem sweep_service (i : Fin 4096) (j : Fin 80) : sweepSlot j ≠ serviceSlot i := by
  intro eq
  have k := congrArg Fin.val eq
  change 4224+j.val = 128+i.val at k
  omega

theorem sweep_memo (i : Fin WordCount) (j : Fin 80) : sweepSlot j ≠ slot i := by
  intro eq
  have k := congrArg Fin.val eq
  change 4224+j.val = i.val at k
  have : i.val < 16 := i.isLt
  omega

def sweep : Routine R_back 10 :=
  (RegisterMap.program Margin.purge sweepSlot).bank Total

def join : Routine R_back 10 := .seq zero first (.seq zero erase (.seq zero sweep last))
def deliver (flip : Bool) : Routine 32 10 :=
  .seq (Banks.right 16 16 8) (detachHull flip) (IndexedHull.program flip)
def splice (flip : Bool) : Routine R_back 10 :=
  RegisterMap.program (RegisterMap.program (deliver flip)
    (Banks.right DisjointCoreBack.StageWidth 32)) (Banks.right R_core Total)
def copies : Routine R_back 10 :=
  .seq zero (rCopy (resultPort 0) zero) (rCopy (resultPort 9) rootPort)

def body (flip : Bool) : Routine R_back 10 :=
  .seq zero join (.seq zero (updateCore.bank Total) (.seq zero (splice flip) copies))

def serviced (flip : Bool) (c : Suite) : Routine R_back 10 :=
  .seq zero (body flip) (RegisterMap.program c access)

def spine (flip : Bool) (c : Suite) : Routine R_spine_back 10 :=
  Banks.join (serviced flip c) Selective.Visible.refresh 8

def load (flip : Bool) (c : Suite) : Routine BackPrep.LoadWidth 10 :=
  .seq BackPrep.loadGuard BackPrep.loadBackBanksRoutine (RegisterMap.program (spine flip c) BackPrep.backPorts)

open BackChain (prepPorts loadPorts)
def back (flip : Bool) (c : Suite) : Routine BackChainWidth 10 :=
  .seq ⟨0, by have := BackChain.room; omega⟩
    (.seq ⟨0, by have := BackChain.room; omega⟩
      (RegisterMap.program (RenewPrep.prepareRenew 6 false) (prepPorts false))
      (RegisterMap.program (RenewPrep.prepareRenew 7 true) (prepPorts true)))
    (RegisterMap.program (load flip c) loadPorts)

def wire (flip : Bool) (c : Suite) : Routine WireToBackWidth 10 :=
  .seq (wirePort 8) (RegisterMap.program CrossingWire.wireCrossingsRoutine (Banks.right BackChainWidth 24))
    (.seq (wirePort 8) routeWireToBack ((back flip c).bank 24))

theorem load_runs {flip : Bool} {c : Suite} {s t : Store BackPrep.LoadWidth 10} {u : Store R_spine_back 10}
    {time peak : ℕ}
    (prep : BackPrep.loadBackBanksRoutine.Runs s t BackPrep.loadBackBanksCost s.size)
    (go : (spine flip c).Runs (RegisterMap.gather BackPrep.backPorts t) u time peak) :
    (load flip c).Runs s (RegisterMap.store BackPrep.backPorts t.reg u)
      (BackPrep.loadBackBanksCost+1+time) (max s.size peak) := by
  have next := RegisterMap.runs _ BackPrep.backPorts t.reg go
  rw [RegisterMap.store_gather] at next
  exact Routine.seq_runs BackPrep.loadGuard prep next

end Repair

end DCH.Unified.Merger.PhysMergerFinal.Finish
