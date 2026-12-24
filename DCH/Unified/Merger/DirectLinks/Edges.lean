module

public import DCH.Unified.Merger.DirectLinks.Walk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Back
open Splice

def enter (side : Bool) : Step regs 10 := .seqList [
  .clear 8,.copy 21 11,.ifEq 21 8 (.read 18 (Seed.field side) 10) (.read 21 1 10),
  .read 28 4 12,.clear 3,.ifEq 12 29 (.clear 2) (.copy 12 2)]

def Incoming (s : State) (side : Bool) (head : Word) :=
  ∃ root i r, s.reg 18 = .ptr root ∧ s.reg 21 = prev root i ∧
    s.heap.lookup i = some r ∧ r (slot side root i) = head

def Cross (h : Rows 10) (ls bs rs : List ℕ) :=
  ∃ j v, Search.back ls = .ptr j ∧ h.lookup j = some v ∧
    Spine 4 h (v 4) (bs ++ rs) ∧ (v 4 = Search.front rs ↔ bs = [])

variable {s : State} {side : Bool} {ls bs rs : List ℕ} {cs : List Cell} {w : Word}
    {h : Rows 10} {ps : List TaggedPoint}

theorem firstOf {w} (p : Spine 4 h w bs) : w = Search.front bs := by
  cases bs with
  | nil => exact p
  | cons => exact p.1

theorem near (a : Bypass.Paired h ps (ls ++ bs ++ rs)) (nonempty : ls ≠ [])
    (sub : Seed.Contains h s.heap) : Cross s.heap ls bs rs := by
  have sp := a.spine.mono (h2:=s.heap) (fun i m => by
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (a.spine.mem_keys _ m))
    exact (sub _ _ rd).trans rd.symm)
  have nd := a.nd
  rw [List.append_assoc] at sp nd
  obtain ⟨xs,j,rfl⟩ : ∃ xs j, ls = xs ++ [j] :=
    ⟨_,_,(List.dropLast_append_getLast nonempty).symm⟩
  rw [List.append_assoc,List.cons_append,List.nil_append] at sp
  have drop {xs : List ℕ} {w} (p : Spine 4 s.heap w (xs ++ j :: (bs ++ rs))) :
      ∃ v, s.heap.lookup j = some v ∧ Spine 4 s.heap (v 4) (bs ++ rs) := by
    induction xs generalizing w with
    | nil => exact p.2
    | cons i xs ih =>
      obtain ⟨_,_,_,tl⟩ := p
      exact ih tl
  obtain ⟨v,read,path⟩ := drop sp
  refine ⟨j,v,by simp [Search.back,Search.front,Arena.front],read,path,?_⟩
  have nx := firstOf path
  rw [nx]
  have distinct := (List.nodup_append.mp nd).2.1
  cases bs with
  | nil => simp
  | cons i bs =>
    have miss := (List.nodup_cons.mp distinct).1
    cases rs with
    | nil => simp [Search.front,Arena.front]
    | cons j rs =>
      have ne : i ≠ j := fun e => miss (List.mem_append_right _ (e ▸ List.mem_cons_self))
      simp [Search.front,Arena.front,ne]

theorem enter_runs (a : Incoming s side (first cs w)) (b : Cross s.heap ls bs rs)
    (left : s.reg 28 = Search.back ls) (right : s.reg 29 = Search.front rs) :
    ∃ t, ((enter side).toRoutine 8).Runs s t 14 s.size ∧ t.heap = s.heap ∧
      t.reg 10 = first cs w ∧ t.reg 11 = s.reg 21 ∧
      Spine 4 t.heap (t.reg 12) (bs ++ rs) ∧ t.reg 2 = Search.front bs ∧ t.reg 3 = .nil ∧
      t.reg 8 = .nil ∧ ∀ i : Fin regs, i = 9 ∨ 16 ≤ i.val → t.reg i = s.reg i := by
  obtain ⟨root,i,r,top,p,lk,edge⟩ := a
  obtain ⟨j,v,back,rd,sp,e⟩ := b
  let u := ((((s.put 8 .nil).put 11 (s.reg 21)).put 10 (first cs w)).put 12 (v 4)).put 3 .nil
  let t := u.put 2 (Search.front bs)
  have cond : (if v 4 = Search.front rs then Word.nil else v 4) = Search.front bs := by
    rw [firstOf sp] at e ⊢
    simp only [e]
    cases bs <;> simp [Search.front,Arena.front]
  have ev : (enter side).exec s = some t := by
    by_cases k : i = root
    · subst i
      simp only [slot,↓reduceIte] at edge
      by_cases z : v 4 = Search.front rs <;>
        simp +decide [enter,Step.seqList,Step.exec,Store.put,u,t,p,prev,top,left,back,right,
          lk,rd,edge,← cond,z]
    simp only [slot,k,↓reduceIte] at edge
    by_cases z : v 4 = Search.front rs <;>
      simp +decide [enter,Step.seqList,Step.exec,Store.put,u,t,p,prev,k,left,back,right,
        lk,rd,edge,← cond,z]
  refine ⟨t,(Step.sound _ _ ev).1.mono (by cases side <;> decide) le_rfl,rfl,rfl,rfl,sp,rfl,rfl,rfl,?_⟩
  intro q hq
  have diff : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 8 ∧ q ≠ 10 ∧ q ≠ 11 ∧ q ≠ 12 := by unfold regs at *;omega
  simp [t,u,Store.put,diff.1,diff.2.1,diff.2.2.1,diff.2.2.2.1,diff.2.2.2.2.1,diff.2.2.2.2.2]

end Back

end DCH.Unified.Merger.DirectLinks
