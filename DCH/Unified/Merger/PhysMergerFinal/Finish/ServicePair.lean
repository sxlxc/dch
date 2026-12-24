module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Service
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinService
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepinCode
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
namespace Repair
variable {x : Data} {before g k placed : Heap} {tab : IncidentTable} {w : SpineBack.Window}
  {notes : Notes}

def pair (flip : Bool) : Suite :=
  Banks.join (PinUndo.clean flip) (Repin.code.bank 896) 0

def tailNotes (v : Notes) : Fin 128 → Word :=
  fun i => v (Fin.natAdd 3072 (Fin.castAdd 896 i))

def Stored (job : Work root I J K G u b flip p xs h f src out) (v : Notes) :=
  PinUndo.Saved job (v ∘ Fin.castAdd 1024)

def Cleared (flip : Bool) (v : Notes) (before g : Heap) :=
  ∀ {u b}, Split u before b → ∃ t, (PinUndo.clean flip).Runs
    ⟨v ∘ Fin.castAdd 1024,u⟩ t 167111 u.keys.card ∧ Split t.heap g b

theorem perform (run : Cleared flip notes before g) (repin : Repin.Return x g k (tailNotes notes)) :
    Service before (pair flip) notes k := by
  intro u ext sp
  obtain ⟨t,go,sep⟩ := run sp
  obtain ⟨z,fix_,sep'⟩ := repin.run sep
  let v : Store 4096 10 := ⟨notes,u⟩
  let r : Store (128+896) 10 := ⟨v.extra (R:=3072) (K:=1024),t.heap⟩
  have other := Repin.code.bank_runs (r.extra (R:=128) (K:=896)) fix_
  change (Repin.code.bank 896).Runs
    (r.base.extend (r.extra (R:=128) (K:=896))) _ _ _ at other
  rw [Store.extend_base] at other
  have result := Banks.runs 0 go other
  change Routine.Runs _ ((v.base (R:=3072) (K:=1024)).extend (v.extra (R:=3072) (K:=1024))) _ _ _ at result
  rw [Store.extend_base] at result
  exact ⟨_,result.mono (Nat.le_add_right pinCost 4096) (max_le le_rfl go.output_size),sep'⟩

theorem prepare (run : Cleared flip notes before g)
    (erased : PinUndo.Cleaned job before g)
    (off : ∀ i, i ∉ x.all.map Loc.cache → g.lookup i = before.lookup i)
    (repin : Repin.Return x g k (tailNotes notes))
    (clear : ∀ d, w.dirty d = [])
    (ready : Incoming x tab w J G root placed k) :
    ∃ setup : Prepared x tab w J G root placed before,
      setup.code = pair flip ∧ setup.accepts notes := by
  have frame : Frame before k := by
    refine ⟨repin.keys.trans erased.domain,?_⟩
    intro i r lk
    obtain ⟨s,rd,same⟩ := repin.same i r lk
    obtain ⟨q,rq,prior⟩ := erased.same i s rd
    exact ⟨q,rq,fun j ne => (prior j ne).trans (same j ne)⟩
  have prior := (Restored.of_incoming ready).transfer frame.read
    (fun i miss => (repin.off i miss).trans (off i miss))
  exact ⟨⟨pair flip,fun v => v = notes,k,k,fun _ => False,unpacked k,
    fun _ e => e.elim,fun _ _ _ e => e.elim,fun _ _ _ e => e.elim,clear,
    fun _ _ _ e => e.elim,fun _ _ _ e => e.elim,fun _ eq => eq.symm ▸ perform run repin,
    ⟨frame.keys,frame.low⟩,prior,ready⟩,rfl,rfl⟩

end Repair

end DCH.Unified.Merger.PhysMergerFinal.Finish
