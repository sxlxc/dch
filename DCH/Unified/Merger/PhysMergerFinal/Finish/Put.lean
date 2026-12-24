module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Eraser
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Repair.Put
open RegisterMap
variable {A B C D E J : ℕ}

abbrev Big (A B C D E : ℕ) := A + (((B+C)+D)+E)

variable (B C D E) (e : Fin J ↪ Fin A)

def first (i : Fin B) : Fin (Big A B C D E) :=
  Fin.natAdd A (Fin.castAdd E (Fin.castAdd D (Fin.castAdd C i)))
def next (i : Fin C) : Fin (Big A B C D E) :=
  Fin.natAdd A (Fin.castAdd E (Fin.castAdd D (Fin.natAdd B i)))
def aux (i : Fin J) : Fin (Big A B C D E) :=
  Fin.castAdd _ (e i)

def map : Fin (B+J+C) ↪ Fin (Big A B C D E) where
  toFun := Fin.addCases (Fin.addCases (first B C D E) (aux B C D E e)) (next B C D E)
  inj' := by
    intro i j
    have one {x y} (h : (e x).val = (e y).val) : x = y := e.injective (Fin.ext h)
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j
    · refine Fin.addCases (fun u => ?_) (fun u => ?_) x <;>
        refine Fin.addCases (fun v => ?_) (fun v => ?_) y <;>
        simp [first,aux,Fin.ext_iff] <;> first | omega | exact fun h => congrArg Fin.val (one h)
    · refine Fin.addCases (fun u => ?_) (fun u => ?_) x <;>
        simp [first,aux,next,Fin.ext_iff] <;> omega
    · refine Fin.addCases (fun v => ?_) (fun v => ?_) y <;>
        simp [first,aux,next,Fin.ext_iff] <;> omega
    simp [next,Fin.ext_iff]

variable {B C D E}

def outer (a : Fin A → Word) (b : Fin B → Word) (c : Fin C → Word)
    (d : Fin D → Word) (z : Fin E → Word) (h : Heap) :=
  Banks.store a (Banks.store (Banks.store (Banks.store b c h).reg d h).reg z h).reg h

def inner (b : Fin B → Word) (j : Fin J → Word) (c : Fin C → Word) (h : Heap) :=
  Banks.store (Banks.store b j h).reg c h

theorem read (a : Fin A → Word) (b : Fin B → Word) (c : Fin C → Word)
    (d : Fin D → Word) (z : Fin E → Word) (h : Heap) :
    gather (map B C D E e) (outer a b c d z h) = inner b (a ∘ e) c h := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i
  · refine Fin.addCases (fun y => ?_) (fun y => ?_) x <;>
      simp [map,outer,first,aux,Banks.store,Store.extend]
  simp [map,outer,next,Banks.store,Store.extend]

theorem away (a : Fin A → Word) (b b' : Fin B → Word) (c c' : Fin C → Word)
    (d : Fin D → Word) (z : Fin E → Word) (h g : Heap) (i : Fin (Big A B C D E))
    (off : ∀ j, map B C D E e j ≠ i) :
    (outer a b c d z h).reg i = (outer a b' c' d z g).reg i := by
  revert off
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i
  · simp [outer]
  refine Fin.addCases (fun y => ?_) (fun y => ?_) x
  · refine Fin.addCases (fun u => ?_) (fun u => ?_) y
    · refine Fin.addCases (fun v => ?_) (fun v => ?_) u
      · intro ne
        exact (ne (Fin.castAdd C (Fin.castAdd J v)) (by simp [map,first])).elim
      intro ne
      exact (ne (Fin.natAdd _ v) (by simp [map,next])).elim
    simp [outer,Banks.store,Store.extend]
  simp [outer,Banks.store,Store.extend]

theorem run (a : Fin A → Word) (d : Fin D → Word) (z : Fin E → Word)
    {b b' : Fin B → Word} {c c' : Fin C → Word} {h g : Heap}
    {P : Routine (B+J+C) 10} {n k : ℕ}
    (step : P.Runs (inner b (a ∘ e) c h) (inner b' (a ∘ e) c' g) n k) :
    (program P (map B C D E e)).Runs (outer a b c d z h) (outer a b' c' d z g) n k := by
  let src := outer a b c d z h
  let dst := outer a b' c' d z g
  let f := map B C D E e
  have go := RegisterMap.runs P f src.reg step
  rw [←read e a b c d z h,←read e a b' c' d z g] at go
  change (program P f).Runs (store f src.reg (gather f src)) (store f src.reg (gather f dst)) n k at go
  rw [store_gather] at go
  have eq : store f src.reg (gather f dst) = dst := by
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext i
    by_cases m : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := m
      exact RegisterMap.inside f _ _ _
    have off : ∀ j, f j ≠ i := fun j eq => m ⟨j,eq⟩
    exact (outside _ _ _ off).trans (away e a b b' c c' d z h g i off)
  rw [eq] at go
  exact go

end Repair.Put

end DCH.Unified.Merger.PhysMergerFinal.Finish
