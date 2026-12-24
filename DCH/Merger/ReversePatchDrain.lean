module

public import DCH.Merger.ReversePatchThread
import Mathlib.Tactic

/-! Detach a contiguous range by walking to its saved successor. Each nonterminal iteration tests the pointer, reads the successor and releases one handle. The dead cells' link fields are inaccessible after release. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Cslib.Algorithms.Lean
open scoped Classical

namespace Links


def Store.free (g : Store) (i : Ref) : Store :=
  {g with payload := Function.update g.payload i none}

/-- No length, index or comparison of geometric coordinates is supplied
to the loop. The cursor and the stop pointer are its only arguments
apart from the store. The released list is an audit of the transitions. -/
inductive Drain : Store → Ref → Ref → Store → Tape → ℕ → Prop
  | stop (g : Store) (r : Ref) : Drain g r r g [] 1
  | step {g h : Store} {i r : Ref} {x : Slot} {xs : Tape} {t : ℕ}
      (more : i≠r) (atCell : g.payload i=some x)
      (tail : Drain (g.free i) (g.next i) r h xs t) : Drain g i r h (x::xs) (t+5)

variable {a b i j l r : Ref} {x y : Slot} {xs ys zs : Tape} {g h : Store} {t : ℕ}


theorem Drain.frame (run : Drain g i r h xs t) :
    h.next=g.next ∧ h.prev=g.prev ∧ t=5*xs.length+1 := by
  induction run with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | step _ _ _ ih =>
    obtain ⟨u,v,bill⟩ := ih
    exact ⟨u,v,by rw [List.length_cons]; omega⟩

theorem drain (path : Path g l xs r) (nd : (refs xs).Nodup) (stop : r∉refs xs)
    (live : ∀x∈xs,g.payload (ref x)=some x) :
    ∃h t, Drain g (g.next l) r h xs t ∧
      ∀i,h.payload i=if i∈refs xs then none else g.payload i := by
  induction xs generalizing g l with
  | nil =>
    rw [(path_nil.mp path).1]
    exact ⟨_,_,.stop _ _,fun i => by simp [refs]⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := path_cons.mp path
    change (ref x::refs xs).Nodup at nd
    obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
    have absent := not_or.mp (mt List.mem_cons.mpr (show r∉ref x::refs xs from stop))
    have after (y) (m : y∈xs) : (g.free (ref x)).payload (ref y)=some y := by
      have ne : ref y≠ref x := fun eq => off (eq ▸ List.mem_map_of_mem m)
      simp only [Store.free,Function.update_of_ne ne]
      exact live _ (.tail _ m)
    obtain ⟨h,t,run,freed⟩ := ih (g:=g.free (ref x)) (l:=ref x) tail unique absent.2 after
    rw [head.1]
    refine ⟨_,_,.step (Ne.symm absent.1) (live _ List.mem_cons_self) run,?_⟩
    intro i
    rw [freed]
    by_cases eq : i=ref x
    · subst i
      simp [Store.free,refs]
    · simp [Store.free,refs,eq]

end Links
end DCH.Merger.ReversePatch
