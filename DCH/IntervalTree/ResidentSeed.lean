module

public import DCH.IntervalTree.CachedNames
public import DCH.IntervalTree.SecondaryBatch
import Mathlib.Tactic

/-! Build or extend the actual resident secondaries from a stream of
chunks. An entire list of lines shares one canonical lookup. The
mathematical address table describes the result of those path edits. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean Parametric
open scoped Classical
namespace Install

structure Report where
  range : Range
  lines : List Point

variable {ν : Type*} {H : Type} {D : ℕ → ℕ}

def push (hp : VerticalHeap H D) (r : Report) (store : Resident (SecondaryStore.State H)) :
    TimeM ℕ (Resident (SecondaryStore.State H)) :=
  let edit := store.edit r.range (fun s => SecondaryStore.batch hp s r.lines)
  ⟨edit.ret.getD store,edit.time+1⟩

def run (hp : VerticalHeap H D) (s : Resident (SecondaryStore.State H)) : List Report → TimeM ℕ (Resident (SecondaryStore.State H))
  | [] => ⟨s,1⟩
  | r::rs =>
    let p := push hp r s
    let out := run hp p.ret rs
    ⟨out.ret,p.time+out.time+1⟩

def apply (hp : VerticalHeap H D) (t : Layout ν) (mem : ν → SecondaryStore.State H) (r : Report) :=
  match (t.canonical r.range).ret with
  | none => mem
  | some u => Function.update mem u (SecondaryStore.batch hp (mem u) r.lines).ret

def contents (mem : ν → SecondaryStore.State H) (u) := Columns.Dictionary.contents (mem u).members
def OK (hp : VerticalHeap H D) (mem : ν → SecondaryStore.State H) := ∀ u, (mem u).Valid hp

def additions (t : Layout ν) (rs : List Report) (u : ν) : Finset Point :=
  ((rs.filter (fun r => (t.canonical r.range).ret == some u)).flatMap Report.lines).toFinset

@[simp] theorem additions_nil (t : Layout ν) (u : ν) : additions t [] u = ∅ := rfl

theorem add_cons (t : Layout ν) (r : Report) (rs : List Report) (u : ν) :
    additions t (r::rs) u = (if (t.canonical r.range).ret = some u then r.lines.toFinset else ∅) ∪ additions t rs u := by
  by_cases hm : (t.canonical r.range).ret = some u <;> simp [additions,hm]

def credit (hp : VerticalHeap H D) (t : Layout ν) (mem : ν → SecondaryStore.State H) :=
  ∑ u ∈ t.names.toFinset, SecondaryStore.credit hp (mem u)

theorem push_correct (hp : VerticalHeap H D) (t : Layout ν) (unique : t.names.Nodup)
    (mem : ν → SecondaryStore.State H) (ok : OK hp mem) (r : Report) :
    let after := apply hp t mem r
    let out := push hp r (t.resident mem)
    out.ret = t.resident after ∧ OK hp after ∧
      (∀ u, contents after u = contents mem u ∪ additions t [r] u) ∧
      ∀ cap, (∀ u, (mem u).epoch.live+r.lines.length ≤ cap) →
      out.time+credit hp t after ≤ credit hp t mem+3*t.depth+3+r.lines.length*((6*hp.factor+29)*logBudget cap+1) := by
  have ⟨res,time⟩ := Resident.edit_spec t unique mem r.range (fun s => SecondaryStore.batch hp s r.lines)
  cases home : (t.canonical r.range).ret with
  | none =>
    simp only [home,Option.map_none,Option.elim_none] at res time
    refine ⟨by simp [push,apply,home,res],by simpa [apply,home] using ok,?_,?_⟩
    · intro u; simp [apply,home,add_cons]
    · intro cap _; change _+1+credit hp t _ ≤ _
      simp only [apply,home]; omega
  | some key =>
    let b := SecondaryStore.batch hp (mem key) r.lines
    have ⟨valid,changed,price⟩ := SecondaryStore.batch_ok hp (mem key) (ok key) r.lines
    simp only [home,Option.map_some,Option.elim_some] at res time
    have inside : key ∈ t.names.toFinset := List.mem_toFinset.mpr (t.home_mem r.range home)
    let after := Function.update mem key b.ret
    have same (u : ν) (ne : u ≠ key) : after u = mem u := Function.update_of_ne ne ..
    have atKey : after key = b.ret := Function.update_self ..
    have spec : apply hp t mem r = after := by simp [apply,home,after,b]
    refine ⟨by simp [push,res,spec,after,b],?_,?_,?_⟩
    · rw [spec]
      intro u; by_cases e : u = key
      · subst u; rw [atKey]; exact valid
      · rw [same u e]; exact ok u
    · intro u; rw [spec,add_cons,home]; by_cases e : u = key
      · subst u; simpa [contents,atKey,b] using changed
      · simp [contents,same u e,Ne.symm e]
    · intro cap bound
      have unit := Nat.mul_le_mul_left (6*hp.factor+29) (Rebuild.logBudget_mono (bound key))
      have rest := Nat.mul_le_mul_left r.lines.length (Nat.add_le_add_right unit 1)
      have equal : ∑ z ∈ t.names.toFinset.erase key, SecondaryStore.credit hp (after z) =
          ∑ z ∈ t.names.toFinset.erase key, SecondaryStore.credit hp (mem z) := by
        exact Finset.sum_congr rfl (fun z hz => congrArg (SecondaryStore.credit hp) (same z (Finset.mem_erase.mp hz).1))
      have orig := Finset.sum_erase_add (f := fun u => SecondaryStore.credit hp (mem u)) _ inside
      have updated := Finset.sum_erase_add (f := fun u => SecondaryStore.credit hp (after u)) _ inside
      rw [equal,atKey] at updated
      change (SecondaryStore.batch hp (mem key) r.lines).time + SecondaryStore.credit hp (SecondaryStore.batch hp (mem key) r.lines).ret ≤ _ at price
      rw [spec]
      change _+1+credit hp t after ≤ _
      change _+_ = credit hp t mem at orig
      change _+SecondaryStore.credit hp (SecondaryStore.batch hp (mem key) r.lines).ret = credit hp t after at updated
      omega

def advance (hp : VerticalHeap H D) (t : Layout ν) (m : ν → SecondaryStore.State H) : List Report → ν → SecondaryStore.State H
  | [] => m
  | r::rs => advance hp t (apply hp t m r) rs

theorem run_correct (hp : VerticalHeap H D) (t : Layout ν) (unique : t.names.Nodup)
    (mem : ν → SecondaryStore.State H) (ok : OK hp mem) (rs : List Report) :
    let after := advance hp t mem rs
    (run hp (t.resident mem) rs).ret = t.resident after ∧ OK hp after ∧
      ∀ u, contents after u = contents mem u ∪ additions t rs u := by
  induction rs generalizing mem with
  | nil => exact ⟨rfl,ok,fun u => by simp [contents,advance]⟩
  | cons r rs ih =>
    have ⟨got,one,contentsOne,_⟩ := push_correct hp t unique mem ok r
    have ⟨eq,next,all⟩ := ih _ one
    refine ⟨by simpa only [run,advance,got] using eq,next,?_⟩
    intro u; change contents (advance hp t (apply hp t mem r) rs) u = _
    rw [all,contentsOne,add_cons,add_cons,additions_nil,Finset.union_empty,Finset.union_assoc]

/-- Cost in terms of the output population, the number of chunks and
the number of line occurrences. The live count of a prefix is bounded
by the corresponding final bucket, even in the presence of repetitions. -/
theorem run_cost (hp : VerticalHeap H D) (t : Layout ν) (unique : t.names.Nodup)
    (m : ν → SecondaryStore.State H) (ok : OK hp m) (rs : List Report) (B maxChunk : ℕ)
    (sizes : ∀ u, (contents (advance hp t m rs) u).card ≤ B)
    (small : ∀ r ∈ rs, r.lines.length ≤ maxChunk) :
    (run hp (t.resident m) rs).time+credit hp t (advance hp t m rs) ≤ credit hp t m+
      rs.length*(3*t.depth+4)+(rs.flatMap Report.lines).length*((6*hp.factor+29)*logBudget (B+maxChunk)+1)+1 := by
  induction rs generalizing m with
  | nil => simp [run,advance,Nat.add_comm]
  | cons r rs ih =>
    have ⟨got,one,_,step⟩ := push_correct hp t unique m ok r
    have ⟨_,_,last⟩ := run_correct hp t unique m ok (r::rs)
    have room (u : ν) : (m u).epoch.live ≤ B := by
      have incl : contents m u ⊆ contents (advance hp t m (r::rs)) u := last u ▸ Finset.subset_union_left
      exact (ok u).2.1 ▸ (Finset.card_le_card incl).trans (sizes u)
    have paid := step (B+maxChunk) (fun u => Nat.add_le_add (room u) (small r List.mem_cons_self))
    have tail := ih (apply hp t m r) one sizes (fun a ha => small a (List.mem_cons_of_mem _ ha))
    simp only [run,advance,got,List.length_cons,List.flatMap_cons,List.length_append,Nat.add_mul,Nat.one_mul]
    simp only [Nat.add_mul] at paid tail
    omega

end Install
end DCH.IntervalTree
