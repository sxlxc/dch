module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinWings
import Mathlib.Tactic

/-! Decode the old closed-header polarity without touching either of its vertices. -/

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


abbrev Late := Mem otherCount
variable {m n : Late} {i : Fin 24} {z : SiteData} {b₀ : Bool} {zs : List SiteData}
open TieBookWrapper (bit)
open ArchivePath


def evenFlag (w : Word) : Prop :=
  w = .scalar 2 ∨ w = .scalar 6 ∨ w = .scalar 10 ∨ w = .scalar 14

def testFlag : Op otherCount := .seq (.const 2 3) (.ifEq 2 3 (.const 0 2)
  (.seq (.const 6 3) (.ifEq 2 3 (.const 0 2)
    (.seq (.const 10 3) (.ifEq 2 3 (.const 0 2)
      (.seq (.const 14 3) (.ifEq 2 3 (.const 0 2) (.const 1 2))))))))

theorem even_iff (closed : z.closed = true) : evenFlag z.flags ↔ z.polarity = false := by
  unfold evenFlag SiteData.flags
  rw [closed]
  cases z.leftUsed <;> cases z.rightUsed <;> cases z.polarity <;> norm_num

theorem testFlag_exec (m : Late) :
    ∃ y, testFlag.exec m = some y ∧ Steady m y ∧ y.reg 1 = m.reg 1 ∧
      y.reg 2 = if evenFlag (m.reg 2) then .scalar 0 else .scalar 1 := by
  simp +decide [testFlag,Step.exec,Store.put,evenFlag,Steady]
  split_ifs <;> simp_all

def classify : Op otherCount := .seq (.read 4 6 2) testFlag

theorem classify_exec (ptr : m.reg 4 = .ptr z.addr)
    (lk : Field m.heap z.addr 6 z.flags) (closed : z.closed = true) :
    ∃ y, classify.exec m = some y ∧ Steady m y ∧ y.reg 2 = bit z.polarity := by
  obtain ⟨_,lk,flag⟩ := lk
  obtain ⟨y,go,ok,_,val⟩ := testFlag_exec (m.put 2 z.flags)
  refine ⟨_,?_,⟨ok.1,?_⟩,?_⟩
  · simp [classify,Step.exec,ptr,lk,flag,go]
  · intro i a b c
    exact (ok.2 i a b c).trans (Function.update_of_ne b ..)
  simp only [val,Store.put,Function.update_self,even_iff closed]
  cases z.polarity <;> rfl

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
