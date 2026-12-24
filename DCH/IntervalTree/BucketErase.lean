module

public import DCH.IntervalTree.DensityEdit
import Mathlib.Tactic

/-! Removal by a line handle. Only the physical owner incurs the
hypothetical deletion charge. Distinct live handles denote distinct
lines, allowing both old and reused coordinates over the whole history. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Cslib.Algorithms.Lean Parametric Incidence Finset
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def Distinct (point : ℕ → Point) (s : State H) :=
  ∀ i j, s.links.actual.owner i ≠ none → s.links.actual.owner j ≠ none → point i=point j → i=j

def erase (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (i : ℕ) : TimeM ℕ (State H) :=
  match s.links.actual.owner i with
  | none => ⟨s,1⟩
  | some u =>
    let links := Registry.edit .actual s.links i none
    let heap := SecondaryStore.erase hp (s.heaps u) (point i)
    ⟨⟨links.ret,Function.update s.heaps u heap.ret⟩,links.time+heap.time+3⟩

theorem erase_ok (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s)
    (distinct : Distinct point s) (i : ℕ) :
    let out := erase hp point s i
    Valid hp point out.ret ∧ Distinct point out.ret ∧ out.ret.links.canonical=s.links.canonical ∧
      out.ret.links.actual.owner=Function.update s.links.actual.owner i none ∧
      ∀ U, (∀ u, s.links.actual.owner i=some u → u ∈ U) →
        out.time+credit hp U out.ret ≤ credit hp U s+47+
        (s.links.actual.owner i).elim 0 (fun k => (6*hp.factor+32)*logBudget (s.heaps k).epoch.live+
          hp.factor*(D (s.heaps k).epoch.history+1)) := by
  cases old : s.links.actual.owner i with
  | none =>
    have eq : Function.update s.links.actual.owner i none=s.links.actual.owner := by ext j; by_cases hit : j=i <;> simp [hit,old]
    simp [erase,old,eq,vs,distinct]; omega
  | some u =>
    let out := (erase hp point s i).ret
    let z := SecondaryStore.erase hp (s.heaps u) (point i)
    have ⟨links,time,owner,home⟩ := Registry.edit_ok .actual s.links vs.1 i none
    have ⟨v,change,work⟩ := SecondaryStore.erase_ok hp (vs.2.1 u) (point i) ((vs.2.2 _ _).mpr ⟨i,old,rfl⟩)
    have step : out=⟨(Registry.edit .actual s.links i none).ret,Function.update s.heaps u z.ret⟩ := by simp [out,erase,old,z]
    have atU : out.heaps u=z.ret := by simp [step]
    have other (k) (ne : k≠u) : out.heaps k=s.heaps k := by simp [step,ne]
    have fields : out.links.actual.owner=Function.update s.links.actual.owner i none := by rw [step]; exact owner
    have unique : Distinct point out := by
      intro a b liveA liveB same; rw [fields] at liveA liveB
      have a' : a≠i := fun eq => liveA (eq ▸ Function.update_self ..)
      have b' : b≠i := fun eq => liveB (eq ▸ Function.update_self ..)
      exact distinct a b (by simpa [Function.update_of_ne a'] using liveA) (by simpa [Function.update_of_ne b'] using liveB) same
    have linkOk : out.links.Valid := by rw [step]; exact links
    have canon : out.links.canonical=s.links.canonical := by rw [step]; exact home
    refine ⟨⟨linkOk,?_,?_⟩,unique,canon,fields,?_⟩
    · intro k; change (out.heaps k).Valid hp
      by_cases eq : k=u
      · subst k; rw [atU]; exact v
      · rw [other _ eq]; exact vs.2.1 k
    · intro p k; change p ∈ contents out k ↔ ∃ j, out.links.actual.owner j=some k ∧ point j=p
      rw [fields]
      by_cases eq : k=u
      · subst k
        have newSet : contents out u=(contents s u).erase (point i) := by change Columns.Dictionary.contents (out.heaps u).members=_; rw [atU]; exact change
        rw [newSet,mem_erase,vs.2.2]; constructor
        · rintro ⟨ne,j,own,same⟩
          have diff : j≠i := fun e => ne (same.symm.trans (congrArg point e))
          exact ⟨j,(Function.update_of_ne diff ..).trans own,same⟩
        · rintro ⟨j,own,same⟩
          have diff : j≠i := by intro e; subst j; simp at own
          rw [Function.update_of_ne diff] at own
          exact ⟨fun eq => diff (distinct j i (own ▸ by simp) (old ▸ by simp) (same.trans eq)),j,own,same⟩
      · have eqSet : contents out k=contents s k := by simp [contents,other k eq]
        rw [eqSet,vs.2.2]; apply exists_congr; intro j
        by_cases hit : j=i
        · subst j; simp [old,Ne.symm eq]
        · rw [Function.update_of_ne hit]
    · intro U inside
      have sum := credit_update hp U s out u (inside _ rfl) other
      rw [atU] at sum
      have cost : (erase hp point s i).time = (Registry.edit .actual s.links i none).time+z.time+3 := by simp [erase,old,z]
      rw [cost]; change _+credit hp U out ≤ _
      change z.time+SecondaryStore.credit hp z.ret ≤ _ at work
      simp only [Option.elim_some]; omega

end DCH.IntervalTree.BucketMemory
