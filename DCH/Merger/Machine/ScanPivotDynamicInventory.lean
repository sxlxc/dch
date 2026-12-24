module

public import DCH.Merger.Machine.ScanPivotDynamicComplete
public import DCH.Merger.Machine.ReplaceDirectBorderWalk
import Mathlib.Tactic

/-! Install the descriptor books at creation behind the permanent boundary vertices. The original publish operation still supplies the visible output and its initial handles. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Ordinary Rim Bordered Seeding
open PaperReplace.Extended (Request Safe targets budget Domain)
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {f : Rim.Frame}
  {R : Finset Point} {w : Bordered.State f} {loc : LocatorTable}
  {r : CallResult (Bordered.State f)}
local notation "J" => I.replace d p L

structure Inventory where
  front : List Descriptor
  rear : List Descriptor
  first : ℕ
  last : ℕ

def Own (w : Bordered.State f) (h : Inventory) :=
  Resident w.store h.front h.rear h.first h.last

def reserve (w : Bordered.State f) (h : Inventory) :=
  h.first+h.last+scale*w.store.phi 125

def live (w : Bordered.State f) (h : Inventory) :=
  w.store.size+(h.front.map Ordinary.cells).sum+(h.rear.map Ordinary.cells).sum

def peak (r : CallResult (Bordered.State f)) (h : Inventory) (work : ℕ) :=
  r.peak+(h.front.map Ordinary.cells).sum+(h.rear.map Ordinary.cells).sum+64*work

def install (r : CallResult (Bordered.State f)) (h : Inventory) (work : ℕ) :=
  r.peak+live r.state h+64*work

def creationRate := initialRate 125*9+Bordered.rate
def bound := Bordered.rate+8000*9+64*creationRate+9*capacity 125+Gaps.rate 125+creationRate

variable {h : Inventory} {work : ℕ}

theorem space (ok : Bordered.rep w I loc) (now : Own w h) :
    live w h≤bound*(1+I.left.length+I.right.length) := by
  obtain ⟨rfl,_⟩ := ok
  have small := now.ready.space.2.2
  apply (small.trans (PaperReplace.Extended.lift_bound f w.inputs 8000)).trans
  exact Nat.mul_le_mul_right _ (by unfold bound;omega)

open PaperReplace.Extended.Adapter
inductive Launch (f : Rim.Frame) (I : Inputs) :
    CallResult (Bordered.State f) → Inventory → ℕ → Prop
  | build {b : Builder (f.pad I) false} {a b' i j k}
      (made : Ordinary.Created b a b' k i j) :
    Launch f I (Bordered.publish f I b.result) ⟨a,b',i,j⟩
      (k+((enter f I).time+(trim b.result.output).time))

theorem launch (run : (Bordered.ops f).create I.left I.right r) :
    ∃h work,Launch f I r h work ∧ Own r.state h ∧
      work+reserve r.state h≤ initialRate 125*9*(1+I.left.length+I.right.length)+r.time := by
  obtain ⟨_,raw,create,rfl⟩ := run
  change Direct.Create (f.pad I) false raw at create
  cases create with
  | run b exec checked =>
    obtain ⟨a,b',k,i,j,made⟩ := Ordinary.build exec checked
    have funds : b.result.state.phi 125≤endowment 125*
        (1+(f.pad I).left.length+(f.pad I).right.length) :=
      (made.checked.valid.funds 125).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left _ 1) _))
    have cost : k+i+j+scale*b.result.state.phi 125 ≤ initialRate 125*
        (1+(f.pad I).left.length+(f.pad I).right.length) := by
      rw [initialRate,Nat.add_mul (assembleRate+8080416),Nat.mul_assoc scale]
      exact Nat.add_le_add made.costed (Nat.mul_le_mul_left _ funds)
    have pad := cost.trans (PaperReplace.Extended.lift_bound f I _)
    refine ⟨_,_,.build made,resident made,?_⟩
    change k+((enter f I).time+(trim b.result.output).time)+(i+j+scale*b.result.state.phi 125)≤
      _+(b.result.time+((enter f I).time+(trim b.result.output).time))
    omega

theorem begin_books (valid : f.Suitable R) (domain : Domain R I)
    (run : (Bordered.ops f).create I.left I.right r) :
    ∃loc h work,Launch f I r h work ∧ Own r.state h ∧ Bordered.rep r.state I loc ∧
      r.output=I.visible.map loc.locate ∧ work+reserve r.state h≤bound*(1+I.left.length+I.right.length) ∧
      install r h work≤bound*(1+I.left.length+I.right.length) := by
  obtain ⟨loc,ok,eq,time,scratch⟩ := Bordered.create_correct valid domain run
  obtain ⟨h,t,go,own,bill⟩ := launch run
  have paid : t+reserve r.state h≤creationRate*(1+I.left.length+I.right.length) := by
    rw [creationRate,Nat.add_mul]
    omega
  refine ⟨loc,h,t,go,own,ok,eq,paid.trans (Nat.mul_le_mul_right _ (by unfold bound;omega)),?_⟩
  have memory : live r.state h≤8000*9*(1+I.left.length+I.right.length) :=
    own.ready.space.2.2.trans (by rw [ok.1];exact PaperReplace.Extended.lift_bound f I _)
  unfold install bound
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 64]
  omega

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction
