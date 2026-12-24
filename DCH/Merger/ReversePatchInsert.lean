module

public import DCH.Merger.ReversePatchThread
import Mathlib.Tactic

/-! Install the freshly emitted search handles between two saved links. The slot carries two endpoints and a handle to the existing search state. Writing it never copies a splitter. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Cslib.Algorithms.Lean
open scoped Classical

namespace Links


def Store.connect (g : Store) (l r : Ref) : Store :=
  {g with next := Function.update g.next l r, prev := Function.update g.prev r l}

def Store.alloc (g : Store) (x : Slot) : Store :=
  {g with payload := Function.update g.payload (ref x) (some x)}

/-- Each new handle takes one input step, an allocation, three
payload writes and the two link writes, with loop control included.
The last step connects the saved successor, even on an empty input. -/
def insert (g : Store) (l r : Ref) : Tape → TimeM ℕ Store
  | [] => do
    TimeM.tick 4
    pure (g.connect l r)
  | x::xs => do
    TimeM.tick 12
    insert ((g.alloc x).connect l (ref x)) (ref x) r xs

variable {a b i j l r : Ref} {x y : Slot} {xs ys zs : Tape} {g h : Store} {t : ℕ}


theorem insert_time (g : Store) (l r : Ref) (xs : Tape) :
    (insert g l r xs).time=12*xs.length+4 := by
  induction xs generalizing l g with
  | nil => rfl
  | cons x xs ih =>
    simp only [insert,TimeM.time_bind,TimeM.time_tick,ih,List.length_cons]
    omega

theorem next_same (g : Store) (r : Ref) (outside : i∉l::refs xs) :
    (insert g l r xs).ret.next i=g.next i := by
  induction xs generalizing g l with
  | nil =>
    have ne : i≠l := fun e => outside (e ▸ List.mem_cons_self)
    exact Function.update_of_ne ne _ _
  | cons x xs ih =>
    have off := not_or.mp (mt List.mem_cons.mpr outside)
    simp only [insert,TimeM.ret_bind]
    rw [ih _ off.2]
    exact Function.update_of_ne off.1 _ _

theorem prev_same (g : Store) (l : Ref) (outside : i∉refs xs++[r]) :
    (insert g l r xs).ret.prev i=g.prev i := by
  induction xs generalizing g l with
  | nil =>
    have ne : i≠r := fun e => outside (e ▸ List.mem_cons_self)
    exact Function.update_of_ne ne _ _
  | cons x xs ih =>
    change i∉ref x::(refs xs++[r]) at outside
    have off := not_or.mp (mt List.mem_cons.mpr outside)
    simp only [insert,TimeM.ret_bind]
    rw [ih _ _ off.2]
    exact Function.update_of_ne off.1 _ _

theorem payload_same (g : Store) (l r : Ref) (outside : i∉refs xs) :
    (insert g l r xs).ret.payload i=g.payload i := by
  induction xs generalizing g l with
  | nil => rfl
  | cons x xs ih =>
    change i∉ref x::refs xs at outside
    have off := not_or.mp (mt List.mem_cons.mpr outside)
    simp only [insert,TimeM.ret_bind]
    rw [ih _ _ off.2]
    exact Function.update_of_ne off.1 _ _

theorem inserted (g : Store) (l r : Ref) (nd : (refs xs).Nodup) (m : x∈xs) :
    (insert g l r xs).ret.payload (ref x)=some x := by
  induction xs generalizing g l with
  | nil => cases m
  | cons y ys ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp (show (ref y::refs ys).Nodup from nd)
    simp only [insert,TimeM.ret_bind]
    rcases List.mem_cons.mp m with rfl|tail
    · rw [payload_same _ _ _ off]
      exact Function.update_self _ _ _
    · exact ih _ _ unique tail

theorem path_insert (g : Store) (l r : Ref) (nd : (refs xs).Nodup)
    (low : l∉refs xs) (high : r∉refs xs) : Path (insert g l r xs).ret l xs r := by
  induction xs generalizing g l with
  | nil =>
    apply path_nil.mpr
    simp [insert,Store.connect,Edge]
  | cons x xs ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp (show (ref x::refs xs).Nodup from nd)
    have top := not_or.mp (mt List.mem_cons.mpr (show r∉ref x::refs xs from high))
    have outside : ref x∉refs xs++[r] := by simp [off,Ne.symm top.1]
    simp only [insert,TimeM.ret_bind]
    refine path_cons.mpr ⟨?_,ih _ _ unique off top.2⟩
    unfold Edge
    rw [next_same _ _ (show l∉ref x::refs xs from low),prev_same _ _ outside]
    simp [Store.connect]

end Links
end DCH.Merger.ReversePatch
