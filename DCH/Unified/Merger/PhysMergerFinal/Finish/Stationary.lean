module
public import DCH.Unified.Merger.SpineFront.GuardHistory
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutAssess
import Mathlib.Tactic

/-! Preservation of surviving shortcut lines.
Both optional relocation commands are empty. The same commit program then
takes its no-write branch, and the previous geometric line remains active. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Stationary
open Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}

open Probe (TableWidth TableMem)
open Tip (Register Scratch)


structure Assessed (w : Work root I J K G u b flip p xs h f s out) (east : Bool)
    (a : Register) : Prop where
  zero : a 0 = .nil
  nil : a 5 = .nil

theorem Assessed.miss {a : Register} (ok : Assessed w east a) (_ : a 0 = .nil) :
    a 5 = .nil := ok.nil

theorem Assessed.seen {a : Register} (ok : Assessed w east a) :
    (a 0 = .nil ∨ ∃ i, a 0 = .ptr i) ∧ a 0 = .nil := ⟨.inl ok.zero,ok.zero⟩

theorem Assessed.hit {a : Register} (ok : Assessed w east a) : ∀ i, a 0 = .ptr i → ∃ c l r v,
    c ∈ w.data.cuts b ∧ c.addr = i ∧ AtTip w east c ∧ Place w.data b east c l r v ∧
    a 1 = .ptr v.addr ∧ (a 1 ≠ a 2 ↔ Place.More w.data b c v) ∧
    (a 5 = if Place.More w.data b c v then .nil else .ptr i) ∧
    (Place.More w.data b c v → Snapshot east c v a) := by
  intro i e
  rw [ok.zero] at e
  contradiction

def Tried (w : Work root I J K G u b flip p xs h f s out) (east : Bool)
    (g : Heap) (t : Scratch) :=
  ((t.reg 0 = .nil ∨ ∃ i, t.reg 0 = .ptr i) ∧ t.reg 0 = .nil) ∧ t.heap.keys = g.keys ∧ (t.reg 0 = .nil → t.heap = g) ∧
    ∀ i, t.reg 0 = .ptr i →
      ∃ c l r v, c ∈ w.data.cuts b ∧ c.addr = i ∧ AtTip w east c ∧
        Place w.data b east c l r v ∧ Result w.data b east c v g t


theorem Tried.same {t : Scratch} (step : Tried w east g t) : t.heap = g :=
  step.2.2.1 step.1.2

theorem Tried.off {t : Scratch} (step : Tried w east g t) (i : ℕ) :
    t.reg 0 ≠ .ptr i := by rw [step.1.2];simp

theorem one_hit {ls rs : Register} (_old : SpineFront.HistoricalTips w.x I K b)
    (left : Assessed w false ls) (_right : Assessed w true rs) :
    ls 0 = .nil ∨ rs 0 = .nil := .inl left.zero

theorem clear {a : Register} (ok : Assessed w east a) : Tried w east g ⟨a,g⟩ := by
  refine ⟨ok.seen,rfl,fun _ => rfl,?_⟩
  simp [ok.zero]

end Stationary

end DCH.Unified.Merger.PhysMergerFinal.Finish
