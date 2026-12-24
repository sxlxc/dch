module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinUndoLog
import Mathlib.Tactic

/-! Recheck each candidate against the recorded headers before clearing its pin. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}



variable {idx : Idx} {vs_ : View} {src dst gs : List Idx}
  {h' g : Heap} {i : ℕ} {row : Row} {m n : Reader}

set_option maxRecDepth 16384

def Available (h : Heap) (vs : View) (src : List Idx) :=
  ∀ k ∈ src, vs k = .nil ∨ ∃ i ∈ h, vs k = .ptr i

def Same (m : Reader) (vs : View) := ∀ j, j ≠ 0 → j ≠ 1 → m.reg j = vs j

def Away (src : List Idx) := ∀ j ∈ src, j ≠ 0 ∧ j ≠ 1

theorem Same.at_ (same : Same m vs_) (far : Away src) (w) :
    savedAt m.reg src w ↔ savedAt vs_ src w := by
  constructor <;> rintro ⟨j,mj,e⟩ <;> refine ⟨j,mj,?_⟩
  · rwa [←same j (far _ mj).1 (far _ mj).2]
  rwa [same j (far _ mj).1 (far _ mj).2]

def visit (idx : Idx) (gs : List Idx) : Try :=
  .ifEq idx 0 .skip (.seq (.read idx 8 1) (test idx gs))

theorem visit_exec (nil : m.reg 0 = .nil) (same : Same m vs_) (far : Away gs)
    (off : idx ≠ 0 ∧ idx ≠ 1) (live : vs_ idx = .nil ∨ ∃ i ∈ m.heap, vs_ idx = .ptr i) :
    ∃ n, (visit idx gs).exec m = some n ∧ n.reg 0 = .nil ∧ Same n vs_ ∧
      Replay vs_ [idx] gs m.heap n.heap := by
  have slot := same idx off.1 off.2
  rcases live with empty|⟨i,hi,ptr⟩
  · refine ⟨m,by simp [visit,Step.exec,nil,slot,empty],nil,same,rfl,?_⟩
    intro j old lk
    simpa [eraseAt,savedAt,empty] using lk
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp hi
  let y := m.put 1 (r 8)
  have clean : y.reg 0 = .nil := by simp +decide [y,Store.put,nil]
  have hold : Same y vs_ := by
    intro j a b
    exact (Function.update_of_ne b ..).trans (same j a b)
  have addr : y.reg idx = .ptr i := (hold idx off.1 off.2).trans ptr
  have ev : (visit idx gs).exec m = (test idx gs).exec y := by
    simp [visit,Step.exec,nil,slot,ptr,lk,y]
  rw [ev,test_exec clean addr lk (show y.reg 1 = r 8 by simp [y,Store.put]),hold.at_ far]
  refine ⟨_,rfl,clean,hold,?_,?_⟩
  · change (if savedAt vs_ gs (r 8) then m.heap.insert i (Function.update r 8 .nil) else m.heap).keys = _
    split
    · rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hi)]
    rfl
  intro j old rd
  change Finmap.lookup j (if savedAt vs_ gs (r 8) then m.heap.insert i
    (Function.update r 8 .nil) else m.heap) = _
  have eq : savedAt vs_ [idx] (.ptr j) ↔ j = i := by simp [savedAt,ptr]
  by_cases yes : j = i
  · subst j
    cases Option.some.inj (lk.symm.trans rd)
    rw [eraseAt,eq]
    split <;> rename_i hit <;> simp [hit,lk]
  simp only [eraseAt,eq,yes,false_and,ite_false]
  split
  · rwa [Finmap.lookup_insert_of_ne _ yes]
  exact rd

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
