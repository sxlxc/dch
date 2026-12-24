module

public import DCH.Hull.ChartRankFresh
import Mathlib.Tactic

/-! Prepare the first rank with room. The absent case appends exactly
one blank header, and the existing case is a pointer copy. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

variable {b : List (Route h)}

inductive Target (addr : Route h → ℕ) (m : Rows 6) :
    List ℕ → List (Route h) → Buckets (Route h) → Prop
  | none : Target addr m [] [] []
  | some {a ids b bs} (head : HeaderAt addr m a b (front ids .nil))
      (rest : Table addr m ids bs) : Target addr m (a::ids) b bs

theorem Table.target (tab : Table addr m ids bs) (g : ℕ) :
    let p := plan g bs
    Target addr m (ids.drop p.levels) p.first p.tail := by
  have rest := tab.drop (plan g bs).levels
  rcases cut_cases bs g with ⟨empty,first,tail⟩|eq
  · rw [empty] at rest
    dsimp only
    rw [first,tail]
    have no := rest.length
    rw [List.eq_nil_of_length_eq_zero no];exact .none
  · rw [eq] at rest
    dsimp only
    generalize ids.drop (plan g bs).levels=xs at rest ⊢
    cases rest with
    | cons hd tl => exact .some hd tl

structure Extension (m k : Rows 6) (ids js : List ℕ) : Prop where
  live : m.keys⊆k.keys
  kept : ∀ i∈m,k.lookup i=m.lookup i
  span : ∀ i∈js,i∈ids ∨ i∉m
  old : ids⊆js
  bound : k.keys.card≤m.keys.card+1

structure Registers (s : Mem) (ids : List ℕ) (src : Word) : Prop where
  flag : s.reg 0=.nil
  one : s.reg 3=.scalar 1
  zero : s.reg 4=.scalar 0
  slot : s.reg 5=src
  blank : s.reg 9=.nil
  end_ : s.reg 10=front ids .nil


theorem ensure_runs (s : Mem) {w} (heap : s.heap=m ∪ frame) (apart : m.Disjoint frame)
    (reg : Registers s ids w) (old : Slot.Release m (s.reg 6))
    (target_ : Target addr m ids b bs) (unique : ids.Nodup) :
    ∃ t k a ys,ensure.Runs s t 9 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Slot.Release k (t.reg 6) ∧ Extension m k ids (a::ys) ∧ (a::ys).Nodup ∧
      HeaderAt addr k a b (front ys .nil) ∧ Table addr k ys bs ∧
      Registers t ids w ∧ t.reg 7=.ptr a ∧ t.reg 11=s.reg 11 := by
  cases target_ with
  | none =>
    have yes : (Comparison.equal 10 9).target s=some true := by
      simp [Comparison.target,reg.end_,reg.blank]
    obtain ⟨go_,fresh⟩ := new_runs s reg.zero
    have run := Routine.branch_runs (Q:=(assign (.copy 10 7)).code 9) yes go_
    rw [heap,Finmap.mem_union,not_or] at fresh
    let a := address s
    let k := m.insert a (blank (s.reg 6))
    refine ⟨grown s,k,a,[],run.mono le_rfl (max_le (Nat.le_succ _) le_rfl),?_,?_,
      prepend old fresh.1,⟨?_,?_,?_,List.nil_subset _,?_⟩,by simp,
      ⟨_,Finmap.lookup_insert _,rfl,rfl,?_,rfl⟩,.empty,
      ⟨reg.flag,reg.one,reg.zero,reg.slot,reg.blank,reg.end_⟩,rfl,rfl⟩
    · simp only [grown,heap,Finmap.insert_union,k,a]
    · intro i hi
      rcases Finmap.mem_insert.mp hi with rfl|m
      · exact fresh.2
      · exact apart i m
    · exact fun _ hi => Finmap.mem_insert.mpr (.inr hi)
    · exact fun i hi => Finmap.lookup_insert_of_ne _ (fun e => fresh.1 (show a∈m from e ▸ hi))
    · intro i mem;obtain rfl := List.mem_singleton.mp mem;exact .inr fresh.1
    · have keys : k.keys=insert a m.keys := by ext;simp [k,Finmap.mem_keys]
      rw [keys];exact Finset.card_insert_le ..
    · simp [blank]
  | @some a ids b bs hd rest =>
    have no : (Comparison.equal 10 9).target s=some false := by
      simp [Comparison.target,reg.end_,reg.blank]
    let t := s.put 7 (.ptr a)
    have ev : (assign (.copy 10 7)).exec s=some t := by
      simp [assign,Script.exec,Atom.exec,Assignment.eval,reg.end_,t]
    have run := Routine.branch_runs (P:=newHeader) no ((Script.sound _ 9 ev).1)
    exact ⟨t,m,a,ids,run.mono (by decide) (max_le (Nat.le_succ _) (Nat.le_succ _)),heap,apart,old,
      ⟨Finset.Subset.refl _,fun _ _ => rfl,fun _ h => .inl h,List.Subset.refl _,Nat.le_succ _⟩,unique,
      hd,rest,⟨reg.flag,reg.one,reg.zero,reg.slot,reg.blank,reg.end_⟩,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
