module
public import DCH.Unified.Merger.DisjointCoreCreate.CutDirection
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

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume Name)
open Bands (Port slot pin Keeps)
namespace Cuts

def both : Bands.Code := .seq (pin 8) (direction false) (direction true)
def bothRate := (MergerReplace.allowance (Bands.rate+Bands.rate+7401)).val

theorem bothRate_le : Bands.rate+Bands.rate+7401 ≤ bothRate := (MergerReplace.allowance _).property

variable {s t : Bank} {I : Inputs} {f h : Heap} {x : Data} {d : Directory} {u : Name}

structure Built (s t : Bank) (x : Data) (I : Inputs) : Prop where
  copies : ∃ g, Copy s.heap g (slot t 6) (x.lane false) (cutPlan I false) ∧
    Copy g t.heap (slot t 7) (x.lane true) (cutPlan I true)
  keep : ∀ i : Port, i.val < 9 → i ≠ 6 → i ≠ 7 → slot t i = slot s i

theorem both_runs (m : Merged d I f s x u h) :
    ∃ t, both.Runs s t (bothRate*volume I) (s.size+832*volume I) ∧ Built s t x I := by
  obtain ⟨y,one,left,k⟩ := direction_runs m.legal (Bands.inputs m) (input m false)
  have save : Keeps s y 4 := by
    intro i hi
    exact k i (by omega) (fun e => by subst i;contradiction)
  obtain ⟨t,two,right,p⟩ := direction_runs m.legal (Bands.retain (Bands.inputs m) left.sub save le_rfl)
    ((input m true).extend left.sub save)
  have sz := one.output_size
  have pos : 1 ≤ volume I := by unfold volume;omega
  refine ⟨t,(Routine.seq_runs _ one two).mono (by
    apply le_trans _ (Nat.mul_le_mul_right _ bothRate_le);simp only [Nat.add_mul];omega)
    (by omega),⟨y.heap,?_,right⟩,?_⟩
  · rw [p 6 (by decide) (by decide)];exact left
  intro i hi a b
  exact (p i hi b).trans (k i hi a)

def withCuts (x : Data) (l r : List Cut) :=
  {x with cuts := fun b => if b then r else l}

structure Materialized (s t : Bank) (x : Data) (I : Inputs) : Prop where
  split : ∃ l r g k, TieBookWrapper.Split t.heap k (g ∪ s.heap) ∧ g.Disjoint s.heap ∧
    Tape g (slot t 6) l ∧ Tape k (slot t 7) r ∧
    (∀ b, ((withCuts x l r).cuts b).map Cut.symbolic = cutPlan I b) ∧
    (∀ b, ∀ c ∈ (withCuts x l r).cuts b, OnLane (x.lane b) c) ∧
    (∀ b, ((withCuts x l r).cuts b).length ≤ (x.lane b).length) ∧
    ∀ᶠ p in levels, ∀ b, CutFacts (withCuts x l r) (painted p I ∅) p b

theorem Built.materialized (a : Built s t x I) (m : Merged d I f s x u h) :
    Materialized s t x I := by
  obtain ⟨y,left,right⟩ := a.copies
  obtain ⟨g,l,first_,lo,eq,own⟩ := left.rows
  obtain ⟨k,r,last,hi,eq',own'⟩ := right.rows
  have sym : ∀ b, ((withCuts x l r).cuts b).map Cut.symbolic = cutPlan I b := by
    intro b;cases b
    · exact eq
    exact eq'
  rw [first_.eq] at last
  refine ⟨l,r,g,k,last,first_.sep,lo,hi,sym,?_,cut_count m.legal m.sources sym,
    initialCutFacts m.legal sym⟩
  intro b;cases b
  · exact own
  exact own'

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
