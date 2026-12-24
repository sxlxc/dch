module
public import DCH.Unified.Merger.PhysMergerFinal.Slot
public import DCH.Unified.Merger.PhysMergerFinal.Tabulate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}

namespace Probe

abbrev Count := 24 + 24
abbrev TableWidth := Width + Count
abbrev TableMem := Store TableWidth 10
def codes (b : Bool) : Fin Count → Routine Width 10 :=
  Fin.addCases (runAt b false) (runAt b true)
def table (b : Bool) := tabulate (codes b) answer
def spec (w : Work root I J K G u b flip p xs h f s out) : Fin Count → Word → Prop :=
  Fin.addCases (Slot w false) (Slot w true)
def pos (east : Bool) (i : Fin 24) : Fin Count :=
  if east then Fin.natAdd 24 i else Fin.castAdd 24 i
def bill (k : ℕ) := Count * (slotCost k + 3)

theorem table_runs (a : Enclosed w t) (bank : Fin R_tp → Word) (vals : Fin Count → Word) :
    ∃ y, (table b).Runs (((copied t w.a.pivot).extend bank).extend vals) y
      (bill (rate*(1+xs.length))) (copied t w.a.pivot).size ∧
      y.base.base = copied t w.a.pivot ∧ ∀ i, spec w i (y.extra i) := by
  refine tabulate_runs (inv:=fun v : Bank => v.base = copied t w.a.pivot)
    (code:=codes b) (src:=answer) (p:=spec w) (k:=slotCost (rate*(1+xs.length)))
    (s:=(copied t w.a.pivot).extend bank) (Store.base_extend ..) ?_ vals
  intro v st i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [codes,spec,Fin.addCases_left]
    exact runAt_runs a false j v st
  simp only [codes,spec,Fin.addCases_right]
  exact runAt_runs a true j v st

def Reading (w : Work root I J K G u b flip p xs h f s out) (y : TableMem) :=
  ∀ z ∈ stream false w.hist, ∃ i : Fin 24, w.sites[i.val]? = some z ∧
    ∀ east, w.Decides z east (y.extra (pos east i))

theorem read {y : TableMem} (ok : ∀ i, spec w i (y.extra i)) : Reading w y := by
  intro z mem
  have hit : z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hit
  let i : Fin 24 := ⟨j,hj.trans_le w.small⟩
  have lk : w.sites[i.val]? = some z := (List.getElem?_eq_getElem hj).trans (congrArg some eq)
  refine ⟨i,lk,?_⟩
  intro east
  have good := ok (pos east i)
  cases east <;> simp only [spec,pos,Bool.false_eq_true,↓reduceIte,Fin.addCases_left,
    Fin.addCases_right] at good <;> exact good z lk mem

end Probe
end DCH.Unified.Merger.PhysMergerFinal.Start
