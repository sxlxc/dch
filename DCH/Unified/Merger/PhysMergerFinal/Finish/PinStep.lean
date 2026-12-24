module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPaths
import Mathlib.Tactic

/-! Hardware step for reading the previous or next eligible cache. -/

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


variable {s g : Heap} {east : Bool} {next_ : Word}


abbrev Mem (W : ℕ) := Store (W+16) 10
abbrev Reg (W : ℕ) := Fin (W+16)
abbrev Slot (W : ℕ) := Reg W → Word
abbrev Op (W : ℕ) := Step (W+16) 10
abbrev Program (W : ℕ) := Routine (W+16) 10
variable {W : ℕ} {m n : Mem W} {k : Reg W} {is : List (Fin W)}


@[simp] theorem ne01 : (0 : Reg W) ≠ 1 := by
  rw [Ne,Fin.ext_iff]
  change ((0 : ℕ) ≠ 1)
  decide
@[simp] theorem ne02 : (0 : Reg W) ≠ 2 := by
  rw [Ne,Fin.ext_iff]
  change ((0 : ℕ) ≠ 2)
  decide
@[simp] theorem ne03 : (0 : Reg W) ≠ 3 := by
  rw [Ne,Fin.ext_iff]
  change ((0 : ℕ) ≠ 3)
  decide
@[simp] theorem ne10 : (1 : Reg W) ≠ 0 := by
  rw [Ne,Fin.ext_iff]
  change ((1 : ℕ) ≠ 0)
  decide
@[simp] theorem ne12 : (1 : Reg W) ≠ 2 := by
  rw [Ne,Fin.ext_iff]
  change ((1 : ℕ) ≠ 2)
  decide
@[simp] theorem ne13 : (1 : Reg W) ≠ 3 := by
  rw [Ne,Fin.ext_iff]
  change ((1 : ℕ) ≠ 3)
  decide
@[simp] theorem ne20 : (2 : Reg W) ≠ 0 := by
  rw [Ne,Fin.ext_iff]
  change ((2 : ℕ) ≠ 0)
  decide
@[simp] theorem ne21 : (2 : Reg W) ≠ 1 := by
  rw [Ne,Fin.ext_iff]
  change ((2 : ℕ) ≠ 1)
  decide
@[simp] theorem ne23 : (2 : Reg W) ≠ 3 := by
  rw [Ne,Fin.ext_iff]
  change ((2 : ℕ) ≠ 3)
  decide
@[simp] theorem ne30 : (3 : Reg W) ≠ 0 := by
  rw [Ne,Fin.ext_iff]
  change ((3 : ℕ) ≠ 0)
  decide
@[simp] theorem ne31 : (3 : Reg W) ≠ 1 := by
  rw [Ne,Fin.ext_iff]
  change ((3 : ℕ) ≠ 1)
  decide
@[simp] theorem ne32 : (3 : Reg W) ≠ 2 := by
  rw [Ne,Fin.ext_iff]
  change ((3 : ℕ) ≠ 2)
  decide

def out (i : Fin W) : Reg W := ⟨16+i.val,by omega⟩

theorem out_inj : Function.Injective (out (W:=W)) := by
  intro i j e
  have eq : 16+i.val = 16+j.val := congrArg Fin.val e
  exact Fin.ext (by omega)

theorem out_off (i : Fin W) (lt : k.val < 16) : k ≠ out i := by
  intro e
  rw [e] at lt
  have : 16 + i.val < 16 := lt
  omega

def step (east : Bool) : Op W :=
  if east then .seq (.read 1 7 2) (.ifEq 2 0 (.read 1 1 1)
    (.seq (.read 2 9 3) (.ifEq 3 0 (.read 1 1 1) (.read 3 6 1))))
  else .seq (.read 1 3 1) (.ifEq 1 0 .skip (.seq (.read 1 7 2)
    (.ifEq 2 0 .skip (.seq (.read 2 8 3) (.seq (.read 3 6 1) (.read 1 1 1))))))

def Steady (m n : Mem W) := n.heap = m.heap ∧
  ∀ i : Reg W, i ≠ 1 → i ≠ 2 → i ≠ 3 → n.reg i = m.reg i

theorem step_exec (nil : m.reg 0 = .nil) (cur : m.reg 1 = .ptr v.addr)
    (move : Advance m.heap east v next_) :
    ∃ n, (step east).exec m = some n ∧ Steady m n ∧ n.reg 1 = next_ := by
  cases move with
  | eastward jump =>
    cases jump with
    | free plain direct =>
      obtain ⟨_,lk,e⟩ := plain
      obtain ⟨_,rd,val⟩ := direct
      cases Option.some.inj (lk.symm.trans rd)
      refine ⟨(m.put 2 .nil).put 1 next_,?_,⟨rfl,?_⟩,by simp [Store.put]⟩
      · simp +decide [step,Step.exec,cur,lk,e,val,Store.put,nil]
      intro i a b _
      simp [Store.put,a,b]
    | fresh hit empty direct =>
      obtain ⟨_,lk,e⟩ := hit
      obtain ⟨_,rd,val⟩ := direct
      cases Option.some.inj (lk.symm.trans rd)
      obtain ⟨_,ck,lim⟩ := empty
      simp +decide [step,Step.exec,cur,lk,e,val,ck,lim,Store.put,nil,Steady]
      intro i a b c
      simp [a,b,c]
    | skip hit exit dst =>
      obtain ⟨_,lk,e⟩ := hit
      obtain ⟨_,ck,lim⟩ := exit
      obtain ⟨_,rd,val⟩ := dst
      simp +decide [step,Step.exec,cur,lk,e,val,ck,lim,rd,Store.put,nil,Steady]
      intro i a b c
      simp [a,b,c]
  | first link =>
    obtain ⟨_,lk,e⟩ := link
    simp +decide [step,Step.exec,cur,lk,e,Store.put,nil,Steady]
    intro i a b c
    simp [a]
  | clear link plain =>
    obtain ⟨_,lk,e⟩ := link
    obtain ⟨_,rd,val⟩ := plain
    simp +decide [step,Step.exec,cur,lk,e,val,rd,Store.put,nil,Steady]
    intro i a b c
    simp [a,b]
  | marked link tag entry start next =>
    obtain ⟨_,lk,e⟩ := link
    obtain ⟨_,rd,val⟩ := tag
    obtain ⟨_,read,ptr⟩ := entry
    obtain ⟨_,cache,back⟩ := start
    obtain ⟨_,guard,q⟩ := next
    simp +decide [step,Step.exec,cur,lk,e,val,rd,read,ptr,cache,back,guard,q,Store.put,nil,Steady]
    intro i a b c
    simp [a,b,c]

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
