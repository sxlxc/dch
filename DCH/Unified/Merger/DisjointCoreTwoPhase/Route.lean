module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Dispatch
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Close
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete (rConst rConst_runs ifEq ifEq_true ifEq_false)
namespace Dispatch

def tags : List Action := [.ray false,.ray true,.probe false,.probe true,
  .walk false,.walk true,.terminal]

def route (body : Action → Machine) : List Action → Machine
  | [] => body .reopen
  | x::xs => .seq (port 27) (rConst x.tag (port 31))
      (ifEq (port 13) (port 31) (body x) (route body xs))

theorem tag_inj (x y : Action) (eq : x.tag = y.tag) : x = y := by
  cases x <;> cases y <;> (repeat' (rename_i b; cases b)) <;> norm_num [Action.tag] at *

structure Popped (s t : State) (z : SiteData) (p q l r w : Word) : Prop where
  heap : t.heap = s.heap.insert z.addr (siteRow z p q l r)
  bank : saved t = saved s
  ptr : (low t).reg 0 = .ptr z.addr
  tail : (low t).reg 1 = w
  flags : (low t).reg 6 = z.flags
  handle : (low t).reg 7 = z.handle
  tag : (low t).reg 13 = .scalar (action z).tag
  size : t.size ≤ s.size

variable {s u : State} {z : SiteData} {p q l r w : Word}

theorem Popped.put (pop : Popped s u z p q l r w) (x : Action) :
    Popped s (u.put (port 31) (.scalar x.tag)) z p q l r w :=
  ⟨pop.heap,by rw [← pop.bank];funext i;exact Function.update_of_ne (apart i 31) ..,
    pop.ptr,pop.tail,pop.flags,pop.handle,pop.tag,pop.size⟩

theorem route_any (xs : List Action)
    (pop : Popped s u z p q l r w) (mem : action z ∈ xs ∨ action z = .reopen) :
    ∃ v, Popped s v z p q l r w ∧
      ∀ (body : Action → Machine) {t k peak}, s.size ≤ peak → (body (action z)).Runs v t k peak →
        (route body xs).Runs u t (k+3*xs.length) peak := by
  induction xs generalizing u with
  | nil =>
    have eq := mem.resolve_left (by simp)
    exact ⟨u,pop,fun _ {_ _ _} _ go => by rw [eq] at go;exact go⟩
  | cons x xs ih =>
    let j := u.put (port 31) (.scalar x.tag)
    have read : j.reg (port 13) = .scalar (action z).tag := (pop.put x).tag
    have val : j.reg (port 31) = .scalar x.tag := rfl
    have one := rConst_runs u x.tag (port 31)
    by_cases same : action z = x
    · refine ⟨j,pop.put x,?_⟩
      intro body t k peak sz go
      rw [same] at go
      have yes := ifEq_true (Q:=route body xs) (show j.reg (port 13) = j.reg (port 31)
        by rw [read,same,val]) go
      rw [route]
      exact (Routine.seq_runs (port 27) one yes).mono (by simp;omega) (max_le (pop.size.trans sz) (max_le (pop.size.trans sz) le_rfl))
    obtain ⟨v,a,call⟩ := ih (pop.put x) (by simpa [same] using mem)
    have diff : j.reg (port 13) ≠ j.reg (port 31) := by
      rw [read,val];exact fun h => same (tag_inj _ _ (Word.scalar.inj h))
    refine ⟨v,a,?_⟩
    intro body t k peak sz go
    have no := ifEq_false (P:=body x) diff (call body sz go)
    rw [route]
    exact (Routine.seq_runs (port 27) one no).mono (by simp;omega) (max_le (pop.size.trans sz) (max_le (pop.size.trans sz) le_rfl))

theorem route_runs (body : Action → Machine) (xs : List Action)
    (pop : Popped s u z p q l r w) (mem : action z ∈ xs ∨ action z = .reopen) :
    ∃ v, Popped s v z p q l r w ∧
      ∀ {t k peak}, s.size ≤ peak → (body (action z)).Runs v t k peak →
        (route body xs).Runs u t (k+3*xs.length) peak := by
  obtain ⟨v,h,run⟩ := route_any xs pop mem
  exact ⟨v,h,run body⟩

end Dispatch
end DCH.Unified.Merger.DisjointCoreTwoPhase
