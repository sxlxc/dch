module
public import DCH.Unified.Merger.DisjointCoreCreate.CellLast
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

open Cuts
namespace Cell

def storeRadius : Step 38 10 := .seq (.copy 2 37) (.copy 35 0)
def storeTail : Step 38 10 := .seq (.copy 1 35) (.copy 36 0)
def finishInit : Step 38 10 := .seq (.copy 1 36) (.clear 0)
def initLanes : Code := .seq 8 (rCopy 35 0) (.seq 8 (Payload.range.bank 22)
  (.seq 8 (storeRadius.toRoutine 8) (.seq 8 (endOf.bank 22)
    (.seq 8 (storeTail.toRoutine 8) (.seq 8 (endOf.bank 22) (finishInit.toRoutine 8))))))

variable {s : State} {xs ys : List Loc}

theorem initLanes_runs (left : path s.heap xs) (right : path s.heap ys)
    (l : s.reg 35 = first xs) (r : s.reg 36 = first ys) :
    ∃ t a, initLanes.Runs s t (16*(xs.length+ys.length)+31) s.size ∧
      t.heap = s.heap ∧ t.reg 0 = .nil ∧ t.reg 35 = Payload.last xs ∧
      t.reg 36 = Payload.last ys ∧ t.reg 37 = .scalar a ∧ Payload.Brackets a xs := by
  let u := s.put 0 (s.reg 35)
  have one := rCopy_runs s 35 0
  obtain ⟨y,a,go,hp,rad,ok⟩ := Payload.range_runs (s:=localRegs u) left l
  obtain ⟨v,two,e,save⟩ := small_run go
  subst y
  let w := (v.put 37 (v.reg 2)).put 0 (v.reg 35)
  have three : (storeRadius.toRoutine 8).Runs v w 3 v.size := (Step.sound _ _ rfl).1
  have a₁ : v.heap = s.heap := hp
  have a₂ : w.heap = s.heap := hp
  have source : path (localRegs w).heap xs := by change path w.heap xs;rw [a₂];exact left
  obtain ⟨b,run,h,tail⟩ := endOf_runs (s:=localRegs w) source ((save 19).trans l)
  obtain ⟨p,four,eq,keep⟩ := small_run run
  subst b
  let q := (p.put 35 (p.reg 1)).put 0 (p.reg 36)
  have five : (storeTail.toRoutine 8).Runs p q 3 p.size := (Step.sound _ _ rfl).1
  have a₃ : p.heap = s.heap := h.trans a₂
  have a₄ : q.heap = s.heap := a₃
  have other : path (localRegs q).heap ys := by change path q.heap ys;rw [a₄];exact right
  obtain ⟨c,act,ret,last⟩ := endOf_runs (s:=localRegs q) other ((keep 20).trans ((save 20).trans r))
  obtain ⟨j,six,match_,stable⟩ := small_run act
  subst c
  let t := (j.put 36 (j.reg 1)).put 0 .nil
  have seven : (finishInit.toRoutine 8).Runs j t 3 j.size := (Step.sound _ _ rfl).1
  have a₅ : j.heap = s.heap := ret.trans a₄
  refine ⟨t,a,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three
    (Routine.seq_runs 8 four (Routine.seq_runs 8 five (Routine.seq_runs 8 six seven)))))).mono
    (by omega) ?_,a₅,rfl,(stable 19).trans tail,last,(stable 21).trans ((keep 21).trans rad),ok⟩
  change max s.size (max s.size (max v.size (max w.size (max p.size (max q.size j.size))))) ≤ _
  simp only [Store.size,a₁,a₂,a₃,a₄,a₅,max_self,le_refl]

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
