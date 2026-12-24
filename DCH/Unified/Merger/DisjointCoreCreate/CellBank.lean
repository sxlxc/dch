module
public import DCH.Unified.Merger.DisjointCoreCreate.CellBuild
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bands SymbolicCreate
namespace Cell

theorem room : 38 ≤ spare := by
  have le := (MergerReplace.allowance (predicateBank + PointerBridgeSearch.PtrRegs +
    SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R)).property
  unfold spare
  apply le_trans _ le
  unfold SymbolicCreate.CreateRegs SymbolicCreate.GuardRegs SymbolicCreate.symCmpXRegs
  omega

def port : Fin 38 ↪ Fin R_core :=
  (Fin.natAddEmb 35).trans (Fin.castLEEmb (by unfold R_core;have := room;omega))
def view (s : Bank) := RegisterMap.gather port s
def visit (d : Bool) : Bands.Code := .seq (pin 8) (rCopy (Bands.work 4) (port 22))
  (.seq (pin 8) (rCopy (Bands.work 5) (port 1)) (RegisterMap.program (build d) port))
def frozen (s t : Bank) := ∀ i : Fin R_core, i.val < 35 → t.reg i = s.reg i

theorem apart (i : Fin R_core) (h : i.val < 35) (j : Fin 38) : port j ≠ i := by
  intro e
  have k := congrArg Fin.val e
  change 35+j.val = i.val at k
  omega

theorem below (j : Fin 16) : (Bands.work j).val < 35 := by
  change 19+j.val < 35;omega

variable {s t : Bank} {gs : List SymGap} {f : Heap}

theorem protected_ (h : Origins.same s t) (i : Fin 38) : t.reg (port i) = s.reg (port i) :=
  h.2 _ fun j => (apart _ (below j) _).symm

theorem frozen.cursor {B : MergerInit.Retain.Book} (h : frozen s t) (p : Origins.At B f (scratch s) gs) :
    Origins.At B f (scratch t) gs := by
  have reg : (scratch t).reg = (scratch s).reg := funext fun j => h _ (below j)
  unfold Origins.At;rw [reg];exact p

theorem visit_runs {d : Bool} {n : ℕ} (sz : s.size ≤ n) {Post : State → ℕ → Prop}
    (act : ∀ a : State, a.heap = s.heap → a.reg 0 = s.reg (port 0) →
      a.reg 35 = s.reg (port 35) → a.reg 36 = s.reg (port 36) → a.reg 37 = s.reg (port 37) →
      a.reg 22 = s.reg (Bands.work 4) → a.reg 1 = s.reg (Bands.work 5) →
      ∃ u k, (build d).Runs a u k n ∧ Post u k) :
    ∃ t k, (visit d).Runs s t (k+4) n ∧ frozen s t ∧ Post (view t) k := by
  let y := s.put (port 22) (s.reg (Bands.work 4))
  let v := y.put (port 1) (s.reg (Bands.work 5))
  have w : y.reg (Bands.work 5) = s.reg (Bands.work 5) :=
    by simp only [y,Store.put,Function.update_of_ne (apart _ (below 5) 22).symm]
  have a := rCopy_runs s (Bands.work 4) (port 22)
  have b := rCopy_runs y (Bands.work 5) (port 1)
  rw [w] at b
  have get (i : Fin 38) : (view v).reg i = if i = 1 then s.reg (Bands.work 5)
      else if i = 22 then s.reg (Bands.work 4) else s.reg (port i) := by
    simp only [view,RegisterMap.gather,Function.comp_apply,v,y,Store.put,
      Function.update_apply,EmbeddingLike.apply_eq_iff_eq]
  obtain ⟨u,k,go,post⟩ := act (view v) rfl (by rw [get];rfl) (by rw [get];rfl)
    (by rw [get];rfl) (by rw [get];rfl) (by rw [get];rfl) (by rw [get];rfl)
  have main := RegisterMap.runs _ port v.reg go
  rw [view,RegisterMap.store_gather] at main
  refine ⟨_,k,(Routine.seq_runs _ a (Routine.seq_runs _ b main)).mono (by omega)
    (max_le sz (max_le sz le_rfl)),?_,by rw [view,RegisterMap.gather_store];exact post⟩
  intro i hi
  exact (RegisterMap.outside port v.reg _ (apart i hi)).trans
    ((Function.update_of_ne (apart i hi 1).symm ..).trans (Function.update_of_ne (apart i hi 22).symm ..))

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
