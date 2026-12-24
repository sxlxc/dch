module

public import DCH.IntervalTree.Registry
public import DCH.IntervalTree.SecondaryBatch
import Mathlib.Tactic

/-! A mutable table of resident heaps and incidence links. During a
cleanup the old heap is destroyed once. Every surviving member is
reinserted through its saved canonical address, without an expensive
secondary deletion per resident line. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Cslib.Algorithms.Lean Parametric Incidence Finset
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

structure State (H : Type) where
  links : Registry.State
  heaps : ℕ → SecondaryStore.State H

def contents (s : State H) (u : ℕ) := Columns.Dictionary.contents (s.heaps u).members

/-- Each line record supplies its coordinates. A handle is passed from
the incidence list and remains available throughout a relocation. -/
def Valid (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) : Prop :=
  s.links.Valid ∧ (∀ u, (s.heaps u).Valid hp) ∧ ∀ p u, p ∈ contents s u ↔ ∃ i, s.links.actual.owner i=some u ∧ point i=p

def empty (hp : VerticalHeap H D) : State H := ⟨Registry.empty,fun _ => SecondaryStore.empty hp⟩

theorem empty_valid (hp : VerticalHeap H D) (point : ℕ → Point) : Valid hp point (empty hp) :=
  ⟨Registry.empty_valid,fun _ => SecondaryStore.empty_ok hp,fun _ _ => by simp [empty,Registry.empty,Incidence.empty,contents,SecondaryStore.empty,Columns.Dictionary.contents]⟩

def credit (hp : VerticalHeap H D) (U : Finset ℕ) (s : State H) := ∑ k ∈ U, SecondaryStore.credit hp (s.heaps k)

theorem credit_update (hp : VerticalHeap H D) (U : Finset ℕ) (s t : State H) (u : ℕ) (inside : u ∈ U)
    (unchanged : ∀ k, k≠u → t.heaps k=s.heaps k) :
    credit hp U t+SecondaryStore.credit hp (s.heaps u) = credit hp U s+SecondaryStore.credit hp (t.heaps u) := by
  have l := Finset.sum_erase_add (f := fun k => SecondaryStore.credit hp (s.heaps k)) _ inside
  have r := Finset.sum_erase_add (f := fun k => SecondaryStore.credit hp (t.heaps k)) _ inside
  have same : ∑ k ∈ U.erase u, SecondaryStore.credit hp (t.heaps k) =
      ∑ k ∈ U.erase u, SecondaryStore.credit hp (s.heaps k) := by
    apply Finset.sum_congr rfl; intro k hk; rw [unchanged k (Finset.mem_erase.mp hk).1]
  rw [same] at r; unfold credit; omega

def editHome (s : State H) (i : ℕ) (target : Option ℕ) : TimeM ℕ (State H) :=
  let a := Registry.edit .canonical s.links i target
  ⟨{s with links := a.ret},a.time+1⟩

theorem editHome_ok (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s) (i : ℕ) (dest : Option ℕ) :
    let z := editHome s i dest
    Valid hp point z.ret ∧ z.ret.links.actual=s.links.actual ∧ z.ret.links.canonical.owner = Function.update s.links.canonical.owner i dest ∧
      z.ret.heaps=s.heaps ∧ z.time≤45 := by
  obtain ⟨ok,time,homes,actual⟩ := Registry.edit_ok .canonical s.links vs.1 i dest
  refine ⟨⟨ok,vs.2.1,fun p u => ?_⟩,actual,homes,rfl,by change _+1≤45; omega⟩
  change _ ↔ ∃ i, (Registry.edit .canonical s.links _ _).ret.actual.owner i = _ ∧ _; rw [actual]; exact vs.2.2 _ _

/-- Attach an absent line to a populated bucket. A missing canonical
address leaves the line unstored. -/
def place (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (i : ℕ) : Option ℕ → TimeM ℕ (State H)
  | none => ⟨s,1⟩
  | some u =>
    let links := Registry.edit .actual s.links i (some u)
    let heap := SecondaryStore.put hp (s.heaps u) (point i)
    ⟨⟨links.ret,Function.update s.heaps u heap.ret⟩,links.time+heap.time+3⟩

theorem place_ok (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s) (i : ℕ)
    (fresh : s.links.actual.owner i=none) (dest : Option ℕ) :
    let z := place hp point s i dest
    Valid hp point z.ret ∧ z.ret.links.canonical=s.links.canonical ∧
      z.ret.links.actual.owner=Function.update s.links.actual.owner i dest ∧
      (∀ k, contents z.ret k = (if dest=some k then {point i} else ∅) ∪ contents s k) ∧
      ∀ U, (∀ u, dest=some u → u ∈ U) → ∀ cap, (∀ u, dest=some u → (s.heaps u).epoch.live+1 ≤ cap) →
        z.time+credit hp U z.ret ≤ credit hp U s+(6*hp.factor+29)*logBudget cap+48 := by
  cases dest with
  | none =>
    have same : Function.update s.links.actual.owner i none = s.links.actual.owner := by ext j; by_cases eq : j=i <;> simp [eq,fresh]
    exact ⟨vs,rfl,same.symm,fun k => by simp [place],fun U _ cap _ => by change 1+credit hp U s ≤ credit hp U s+(6*hp.factor+29)*logBudget cap+48; omega⟩
  | some u =>
    let out := (place hp point s i (some u)).ret
    have ⟨links,time,owner,home⟩ := Registry.edit_ok .actual s.links vs.1 i (some u)
    have ⟨heap,newSet,price⟩ := SecondaryStore.put_ok hp (s.heaps u) (vs.2.1 u) (point i)
    have other (k : ℕ) (ne : k≠u) : out.heaps k=s.heaps k := Function.update_of_ne ne ..
    have special : out.heaps u=(SecondaryStore.put hp (s.heaps u) (point i)).ret := Function.update_self ..
    have update (k) : contents out k = (if some u=some k then {point i} else ∅) ∪ contents s k := by
      by_cases eq : k=u
      · subst k; simp [contents,special,newSet]
      · simp [contents,other _ eq,Ne.symm eq]
    refine ⟨⟨links,?_,?_⟩,home,owner,update,?_⟩
    · intro k; by_cases eq : k=u
      · subst k; change (out.heaps u).Valid hp; rw [special]; exact heap
      · change (out.heaps k).Valid hp; rw [other k eq]; exact vs.2.1 k
    · intro p k; change p ∈ contents out k ↔ ∃ j, (Registry.edit .actual s.links i (some u)).ret.actual.owner j=some k ∧ point j=p
      rw [update,owner,Finset.mem_union,vs.2.2]
      constructor
      · rintro (new|⟨j,own,same⟩)
        · by_cases eq : u=k
          · subst k; simp only [ite_true,mem_singleton] at new; exact ⟨i,Function.update_self ..,new.symm⟩
          · simp [eq] at new
        · have ne : j≠i := fun eq => by subst j; rw [fresh] at own; contradiction
          exact ⟨j,(Function.update_of_ne ne ..).trans own,same⟩
      · rintro ⟨j,own,same⟩; by_cases eq : j=i
        · subst j; rw [Function.update_self] at own; simp [own,same]
        · exact Or.inr ⟨j,(Function.update_of_ne eq ..).symm.trans own,same⟩
    · intro U present cap limit
      have total := credit_update hp U s out u (present _ rfl) other
      rw [special] at total
      have unit := Nat.mul_le_mul_left (6*hp.factor+29) (Rebuild.logBudget_mono (limit _ rfl))
      change _+_+3+credit hp U out ≤ _; omega

def removeLinks (s : Registry.State) : List ℕ → TimeM ℕ Registry.State
  | [] => ⟨s,1⟩
  | i::is =>
    let first := Registry.edit .actual s i none
    let out := removeLinks first.ret is
    ⟨out.ret,first.time+out.time+1⟩

theorem removeLinks_ok (s : Registry.State) (vs : s.Valid) (xs : List ℕ) :
    let z := removeLinks s xs
    z.ret.Valid ∧ z.ret.canonical=s.canonical ∧
      (∀ i, z.ret.actual.owner i = if i ∈ xs then none else s.actual.owner i) ∧ z.time ≤ 45*xs.length+1 := by
  induction xs generalizing s with
  | nil => exact ⟨vs,rfl,by simp [removeLinks],le_rfl⟩
  | cons i xs ih =>
    obtain ⟨ok,cost,changed,homes⟩ := Registry.edit_ok .actual s vs i none
    obtain ⟨valid,same,owners,price⟩ := ih _ ok
    refine ⟨valid,same.trans homes,?_,by change _+_+1 ≤ 45*(xs.length+1)+1; omega⟩
    intro j; change (removeLinks _ xs).ret.actual.owner j = _; rw [owners,changed]
    by_cases eq : j=i <;> by_cases inside : j ∈ xs <;> simp [eq,inside]

def clear (hp : VerticalHeap H D) (s : State H) (u : ℕ) : TimeM ℕ (State H × List ℕ) :=
  let xs := enumerate s.links.actual u
  let edits := removeLinks s.links xs.ret
  let space := hp.space (s.heaps u).heap+(s.heaps u).members.size+2
  ⟨(⟨edits.ret,Function.update s.heaps u (SecondaryStore.empty hp)⟩,xs.ret),xs.time+edits.time+space+4⟩

theorem clear_ok (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s) (u : ℕ) :
    let z := clear hp s u
    Valid hp point z.ret.1 ∧ z.ret.1.links.canonical=s.links.canonical ∧ z.ret.2.Nodup ∧
      z.ret.2.length=s.links.actual.count u ∧
      (∀ i, i ∈ z.ret.2 ↔ s.links.actual.owner i=some u) ∧
      (∀ i, z.ret.1.links.actual.owner i = if s.links.actual.owner i=some u then none else s.links.actual.owner i) ∧
      (∀ U, credit hp U z.ret.1 ≤ credit hp U s) ∧ z.time ≤ (2*hp.factor+51)*(z.ret.2.length+1) := by
  let xs := (enumerate s.links.actual u).ret
  let out := (clear hp s u).ret.1
  have ⟨nd,len,member,_⟩ := Registry.counts vs.1 u
  obtain ⟨L,vL⟩ := vs.1.1
  have ⟨eq,tm⟩ := enumerate_ok vL u
  have ⟨ok,homes,removed,time⟩ := removeLinks_ok s.links vs.1 xs
  have owners (i) : out.links.actual.owner i = if s.links.actual.owner i=some u then none else s.links.actual.owner i := by
    change (removeLinks s.links xs).ret.actual.owner i = _
    simp only [removed,show i ∈ xs ↔ _ from member i]
  have other (k) (ne : k≠u) : out.heaps k=s.heaps k := Function.update_of_ne ne ..
  have atU : out.heaps u=SecondaryStore.empty hp := Function.update_self ..
  have subset : contents s u ⊆ xs.toFinset.image point := by
    intro p hp; obtain ⟨i,here,coord⟩ := (vs.2.2 p u).mp hp
    exact Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr ((member i).mpr here),coord⟩
  have sz : (s.heaps u).epoch.live ≤ xs.length := (vs.2.1 u).2.1 ▸
    (Finset.card_le_card subset).trans (Finset.card_image_le.trans (List.toFinset_card_le _))
  refine ⟨⟨ok,?_,?_⟩,homes,nd,len,member,owners,?_,?_⟩
  · intro k; by_cases same : k=u
    · subst k; change (out.heaps u).Valid hp; rw [atU]; exact SecondaryStore.empty_ok hp
    · change (out.heaps k).Valid hp; rw [other k same]; exact vs.2.1 k
  · intro p k; change p ∈ contents out k ↔ ∃ i, out.links.actual.owner i=some k ∧ point i=p
    simp only [owners]; by_cases same : k=u
    · subst k
      have es : contents out u=∅ := by simp [contents,atU,SecondaryStore.empty,Columns.Dictionary.contents]
      simp only [es,notMem_empty,false_iff,not_exists]; intro i; split_ifs <;> simp_all
    · have unchanged : contents out k=contents s k := by simp [contents,other k same]
      rw [unchanged,vs.2.2]
      apply exists_congr; intro i; by_cases atPrev : s.links.actual.owner i=some u <;> simp [atPrev,Ne.symm same]
  · intro U; apply Finset.sum_le_sum; intro k _
    by_cases same : k=u
    · subst k; change SecondaryStore.credit hp (out.heaps u) ≤ _
      simp [atU,SecondaryStore.credit,SecondaryStore.empty,hp.empty_credit,Rebuild.Epoch.potential,Rebuild.bank]
    · change SecondaryStore.credit hp (out.heaps k) ≤ _; rw [other k same]
  · have bound := SecondaryStore.space_bound hp (vs.2.1 u)
    have alloc := Nat.mul_le_mul_left (2*hp.factor+3) (Nat.add_le_add_right sz 1)
    change (enumerate s.links.actual u).time+(removeLinks s.links xs).time+(hp.space (s.heaps u).heap+(s.heaps u).members.size+2)+4 ≤ (2*hp.factor+51)*(xs.length+1)
    change (enumerate s.links.actual u).ret = L u at eq
    change xs = L u at eq; rw [←eq] at tm; nlinarith

end DCH.IntervalTree.BucketMemory
