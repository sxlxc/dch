module
public import DCH.Unified.Merger.SplitterFast.Header
public import DCH.Unified.Merger.SplitterFast.Credit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)


abbrev Body := Regs → (xs : Entries) → ProtectedColoring xs.length → ℕ → Rows → Prop
def Wrapped (j : Bool) (b : Body) : SplitterIO.ClosedRep := fun w es c p h =>
  ∃ v a, Header j w v a h ∧ b v es c p a

def Answer (closed : SplitterIO.ClosedRep) (es : Entries) (c : ProtectedColoring es.length)
    (t : Mem) (f : Rows) (z : ℕ) :=
  (t.reg 29 = .nil ∧ (∀ i, ¬ c.Uncolored i) ∧
    ∃ h, t.heap = h ∪ f ∧ h.Disjoint f ∧ closed (t.reg 0) es c z h) ∨
  (∃ i, ∃ m : Item, c.Uncolored i ∧ es[i-1]? = some (m.key,m.payload) ∧
    ∃ k, Output t (es.take i) (es.drop (i-1)) m f k ∧
      z = k + sizeCredit (es.take i).length + sizeCredit (es.drop (i-1)).length)

theorem Answer.map {a b : SplitterIO.ClosedRep} {es c t f z} (x : Answer a es c t f z)
    (le : ∀ w h, a w es c z h → b w es c z h) : Answer b es c t f z := by
  rcases x with ⟨flag,h,u,eq,d,r⟩ | y
  · exact .inl ⟨flag,h,u,eq,d,le _ _ r⟩
  exact .inr y
