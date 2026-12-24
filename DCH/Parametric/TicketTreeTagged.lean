module

public import DCH.Parametric.TicketTreeCall
public import DCH.Parametric.TaggedKernel
import Mathlib.Tactic

/-! The first call of Tagged.add for either round. The actual issued row
is the one named by the successor epoch. A disjoint current chart can
remain live while the dictionary grows. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open IntervalTree
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {j : ℕ} {h frame : ArenaRows} {d : Directory} {p : Point}

def issueRate := 41+54*factor

theorem first (a : Tagged hs hp j) (p : Point) (big room fresh)
    (s : Full) (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (local_ : Local h s d a.book) (size : h.keys.card≤2*a.data.count)
    (x : s.reg 6=.scalar p.1) (y : s.reg 13=.scalar p.2) (start : s.reg 19=.nil) :
    let z := a.add p big room fresh
    ∃ t k e,issue.Runs s t (issueRate*(j+1)) (2*(a.data.count+1)+frame.keys.card) ∧
      Output h frame t d z.ret.book p k e ∧ k.keys.card≤2*z.ret.data.count := by
  obtain ⟨t,k,e,go,out⟩ := call s heap dis local_ x y start
  have bound : a.book.next ≤ 2^(j+1) := a.allocated.trans ((Nat.le_succ _).trans room)
  have work := price local_.model bound
  have num : (a.add p big room fresh).ret.data.count=a.data.count+1 :=
    ((a.data.rebase (a.book.intern_ok p).1).frame.add p big room fresh).count
  refine ⟨t,k,e,go.mono ?_ ?_,out,?_⟩
  · unfold issueRate
    nlinarith only [work,Nat.zero_le j]
  · unfold Store.size
    rw [heap,split_size dis]
    omega
  · rw [num]
    have rows := out.bound
    omega

end DCH.Parametric.Outer.Catalog.TicketTree
