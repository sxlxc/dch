module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Settled
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch
namespace Phase
variable {s u t : State} {z : SiteData} {l r w : Word}
    {act : Action} {sites : List SiteData} {spent : ℕ}

def top : List SiteData → Word → Word
  | [], a => a
  | z::_, _ => .ptr z.addr

theorem push (out : LocalOutput s u t z l r w act sites spent) :
    (stored act sites = [] ∧ saved t (arg 3) = saved u (arg 3)) ∨
    ∃ y, stored act sites = [y] ∧ saved t (arg 3) = .ptr y.addr ∧
      ∃ tag, t.heap.lookup y.addr = some (siteRow y (saved u (arg 2)) (saved u (arg 3)) tag) := by
  cases out with
  | ray _ _ _ _ _ _ _ _ keep => exact .inl ⟨rfl,congrFun keep _⟩
  | walk res _ _ _ keep =>
    exact .inl ⟨by simp [stored,hit_pending res],keep _ (by decide) (by decide)⟩
  | reversed _ data hp bank =>
    exact .inr ⟨Walk.fragment z,by simp [stored,miss_stored data.inverted],
      by rw [bank,Function.update_self];rfl,Word.ptr z.addr,by rw [hp];exact Finmap.lookup_insert _⟩
  | reopen _ _ _ _ _ _ _ _ _ keep => exact .inl ⟨rfl,congrFun keep _⟩
  | terminal _ _ _ eq _ _ _ _ row _ _ _ link =>
    subst_vars
    exact .inr ⟨_,rfl,link,.nil,row⟩
  | probe heap answer _ bank =>
    rcases answer with ⟨_,root,p,h,rfl,_,_,row,_⟩|⟨_,_,_,_,_,_,_,x,y,rfl,_⟩
    · right
      refine ⟨_,rfl,?_,.nil,by rw [heap];exact row⟩
      simp [bank,pushed,Archive.suspend,SiteData.install]
    exact .inl ⟨rfl,congrFun bank _⟩

theorem Reach.head {xs : List SiteData} {b : Queue} (reach : Reach s xs t b) :
    saved t (arg 3) = top b.done (saved s (arg 3)) := by
  induction reach with
  | base => rfl
  | @step a c v z p q l r w tail done tested picked sites spent k _ _ pop out _ ih =>
    have eq : saved v (arg 3) = saved a (arg 3) := by
      rw [pop.bank]
      have ne {i j : Fin R_core} (d : i.val ≠ j.val) : slot i ≠ slot j :=
        fun h => d (Nat.add_left_cancel (congrArg Fin.val h))
      change (ready a w).reg (slot (arg 3)) = _
      simp (disch := apply ne; decide) only [ready,Store.put,Function.update_of_ne]
      rfl
    rcases push out with ⟨emp,keep⟩|⟨y,ys,ptr,_⟩
    · simpa only [next,emp,List.nil_append] using keep.trans (eq.trans ih)
    simp only [next,ys,List.cons_append,List.nil_append,top,ptr]

theorem Reach.cursor {xs : List SiteData} {b : Queue} (reach : Reach s xs t b)
    (nil : saved s (arg 3) = .nil) :
    saved t (arg 3) = front (b.done.map SiteData.addr) := by
  rw [reach.head,nil]
  cases b.done <;> rfl

end Phase

end DCH.Unified.Merger.DisjointCoreTwoPhase
