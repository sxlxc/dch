module
public import DCH.Unified.Merger.DisjointCoreCreate.CellInit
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

def lanePort (d : Bool) : Port := if d then 1 else 0
def sitePort (d : Bool) : Port := if d then 5 else 4
def enter (d : Bool) : Bands.Code := .seq (pin 8) (rCopy (pin (lanePort d)) (port 35))
  (.seq (pin 8) (rCopy (pin (lanePort (!d))) (port 36)) (RegisterMap.program initLanes port))

variable {s u : Bank} {I : Inputs} {x : Data} {d : Bool} {f : Heap}

theorem pin_ne (i : Port) (j : Fin 38) : pin i ≠ port j :=
  (apart _ (by change i.val < 35;omega) j).symm

theorem enter_runs (lane_ : ∀ b, Lane x s.heap b)
    (cur : ∀ b, slot s (lanePort b) = first (x.lane b)) (d : Bool) :
    ∃ t r, (enter d).Runs s t (16*size x d+35) s.size ∧ t.heap = s.heap ∧
      t.reg (port 0) = .nil ∧ t.reg (port 35) = Payload.last (x.lane d) ∧
      t.reg (port 36) = Payload.last (x.lane (!d)) ∧ t.reg (port 37) = .scalar r ∧
      Payload.Brackets r (x.lane d) ∧ ∀ i, slot t i = slot s i := by
  let y := s.put (port 35) (slot s (lanePort d))
  let v := y.put (port 36) (slot s (lanePort (!d)))
  have a := rCopy_runs s (pin (lanePort d)) (port 35)
  have b := rCopy_runs y (pin (lanePort (!d))) (port 36)
  have lim : (pin (lanePort (!d))).val < 35 := by change (lanePort (!d)).val < 35;omega
  have hold : y.reg (pin (lanePort (!d))) = slot s (lanePort (!d)) :=
    by
      let j : Fin R_core := pin (lanePort (!d))
      change y.reg j = s.reg j
      simp only [y,Store.put,Function.update_of_ne (apart j lim 35).symm]
  rw [hold] at b
  have src (b) := Cuts.path_from (xs:=[]) (vs:=x.lane b) (lane_ b) rfl
  have l : (view v).reg 35 = first (x.lane d) := by
    simp only [v,y,view,RegisterMap.gather,Function.comp_apply,Store.put,
      Function.update_of_ne (port.injective.ne (by decide : (35 : Fin 38) ≠ 36)),Function.update_self,cur]
  have r : (view v).reg 36 = first (x.lane (!d)) := by
    simp only [v,view,RegisterMap.gather,Function.comp_apply,Store.put,Function.update_self,cur]
  obtain ⟨m,z,go,hp,nil,left,right,rad,ok⟩ := initLanes_runs (s:=view v) (src _) (src _) l r
  have run := RegisterMap.runs _ port v.reg go
  rw [view,RegisterMap.store_gather] at run
  refine ⟨_,z,(Routine.seq_runs _ a (Routine.seq_runs _ b run)).mono (by unfold size;omega)
    (max_le le_rfl (max_le le_rfl le_rfl)),hp,(RegisterMap.inside port v.reg m.reg _).trans nil,
    (RegisterMap.inside port v.reg m.reg _).trans left,(RegisterMap.inside port v.reg m.reg _).trans right,
    (RegisterMap.inside port v.reg m.reg _).trans rad,ok,?_⟩
  intro i
  exact (RegisterMap.outside port v.reg m.reg (fun j => (pin_ne i j).symm)).trans
    ((Function.update_of_ne (pin_ne i 36) ..).trans (Function.update_of_ne (pin_ne i 35) ..))

theorem staged (p : Origins.Staged x I d f s) (hp : u.heap = s.heap)
    (save : ∀ i, slot u i = slot s i) : Origins.Staged x I d f u := by
  constructor
  · rw [hp,tempHeads,funext save];exact p.piles
  · rw [hp,save];exact p.records
  rw [hp,save];exact p.markers

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
