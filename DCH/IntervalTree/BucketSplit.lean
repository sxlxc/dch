module

public import DCH.IntervalTree.BucketCleanup
import Mathlib.Tactic

/-! Reclassify the old canonical list at every real B-tree overflow, then
evacuate its actual heap. Previous occupants either retain their unsplit
physical address or come to rest at their final canonical address. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Cslib.Algorithms.Lean Parametric Incidence Finset BTree.Addressed
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def Bounds := ℕ → ℝ × ℝ

def split (hp : VerticalHeap H D) (point : ℕ → Point) (bounds : Bounds) (s : State H) (e : Event) : TimeM ℕ (State H) :=
  let links := Registry.splitHomes s.links e bounds
  let next := clean hp point {s with links := links.ret} e.old
  ⟨next.ret,links.time+next.time+1⟩

def moveHome (b : Bounds) (e : Event) (homes : ℕ → Option ℕ) (i : ℕ) :=
  (homes i).map (e.apply (b i).1 (b i).2)

theorem split_ok (hp : VerticalHeap H D) (point : ℕ → Point) (b : Bounds) (s : State H) (vs : Valid hp point s) (e : Event) :
    let out := split hp point b s e
    let home := moveHome b e s.links.canonical.owner
    Valid hp point out.ret ∧ out.ret.links.canonical.owner=home ∧
      (∀ i, out.ret.links.actual.owner i = if s.links.actual.owner i=some e.old then home i else s.links.actual.owner i) ∧
      ∀ U cap, (∀ i, s.links.actual.owner i=some e.old → ∀ k, home i=some k → k ∈ U) →
        (∀ k ∈ U, (contents out.ret k).card+1 ≤ cap) →
        out.time+credit hp U out.ret ≤ credit hp U s +
          (s.links.actual.count e.old+1)*((6*hp.factor+29)*logBudget cap+2*hp.factor+104)+50*s.links.canonical.count e.old+5 := by
  let changed := Registry.splitHomes s.links e b
  let mid := {s with links := changed.ret}
  have ⟨reg,act,assign,time⟩ := Registry.splitHomes_ok s.links vs.1 e b
  have ok : Valid hp point mid := ⟨reg,vs.2.1,fun p u => by change _ ↔ ∃ i, changed.ret.actual.owner i = _ ∧ _; rw [show changed.ret.actual=_ from act]; exact vs.2.2 _ _⟩
  have ⟨valid,held,owners,price⟩ := clean_ok hp point mid ok e.old
  have hm : mid.links.canonical.owner = moveHome b e s.links.canonical.owner := funext assign
  refine ⟨valid,(congrArg Fields.owner held).trans hm,?_,?_⟩
  · intro i; change (clean hp point mid e.old).ret.links.actual.owner i = _
    rw [owners,hm,show mid.links.actual=_ from act]
  · intro U cap allowed bound
    have c := price U cap (fun i hi k hk => allowed i ((congrArg (fun f : Fields => f.owner i) act).symm.trans hi) k (hm ▸ hk)) bound
    change changed.time+(clean hp point mid e.old).time+1+credit hp U (clean hp point mid e.old).ret ≤ _
    change (clean hp point mid e.old).time+_ ≤ credit hp U s+(mid.links.actual.count e.old+1)*_ at c
    rw [show mid.links.actual=_ from act] at c; change changed.time ≤ _ at time; omega

def splits (hp : VerticalHeap H D) (point : ℕ → Point) (b : Bounds) (s : State H) : List Event → TimeM ℕ (State H)
  | [] => ⟨s,1⟩
  | e::es =>
    let lower := splits hp point b s es
    let upper := split hp point b lower.ret e
    ⟨upper.ret,lower.time+upper.time+1⟩

def finalHome (b : Bounds) (es : List Event) (homes : ℕ → Option ℕ) (i : ℕ) := (homes i).map (redirect (b i).1 (b i).2 es)

def touched (es : List Event) (a : Option ℕ) := ∃ u ∈ es.map Event.old, a=some u

theorem splits_ok (hp : VerticalHeap H D) (point : ℕ → Point) (b : Bounds) (s : State H) (vs : Valid hp point s) (es : List Event) :
    let out := (splits hp point b s es).ret
    let home := finalHome b es s.links.canonical.owner
    Valid hp point out ∧ out.links.canonical.owner=home ∧
      (∀ i, out.links.actual.owner i = if touched es (s.links.actual.owner i) then home i else s.links.actual.owner i) := by
  induction es with
  | nil =>
    refine ⟨vs,funext (fun i => by cases eq : s.links.canonical.owner i <;> simp [splits,finalHome,eq,redirect]),fun i => by simp [splits,touched]⟩
  | cons e es ih =>
    let lower := (splits hp point b s es).ret
    obtain ⟨valid,oldHome,oldActual⟩ := ih
    obtain ⟨next,newHome,newActual,_⟩ := split_ok hp point b lower valid e
    have rule : moveHome b e lower.links.canonical.owner = finalHome b (e::es) s.links.canonical.owner := by
      change lower.links.canonical.owner = _ at oldHome
      rw [oldHome]; ext i
      simp [moveHome,finalHome,redirect,Function.comp_def]
    refine ⟨next,newHome.trans rule,?_⟩
    intro i; rw [show (splits hp point b s (e::es)).ret.links.actual.owner i = _ from newActual i,rule]
    have hits : touched (e::es) (s.links.actual.owner i) ↔ s.links.actual.owner i=some e.old ∨ touched es (s.links.actual.owner i) := by simp [touched]
    have before := oldActual i; change lower.links.actual.owner i = _ at before
    rw [before]; by_cases prev : touched es (s.links.actual.owner i)
    · simp only [prev,ite_true,hits,or_true]
      cases step : finalHome b es s.links.canonical.owner i with
      | none =>
        have full := congrFun rule i
        rw [show lower.links.canonical.owner = _ from oldHome] at full
        change (finalHome b es s.links.canonical.owner i).map _ = _ at full
        rw [step] at full; simp [←full]
      | some k =>
        have full := congrFun rule i
        rw [show lower.links.canonical.owner = _ from oldHome] at full
        change (finalHome b es s.links.canonical.owner i).map _ = _ at full
        rw [step] at full
        by_cases root : k=e.old <;> simp [←full,root,Event.apply]
    · simp [hits,prev]

end DCH.IntervalTree.BucketMemory
