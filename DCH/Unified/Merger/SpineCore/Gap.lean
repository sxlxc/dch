module
public import DCH.Unified.Merger.SpineCore.Gather
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCoreWindow ArchivePath DisjointCoreFront
namespace Extract

variable {h f : Heap} {s : State} {l xs r : List ℕ} {j : Fin 10}

theorem suffix_path (w : Walk h j (xs ++ r)) : Walk h j r := by
  induction xs with
  | nil => exact w
  | cons _ _ ih => exact ih w.2

theorem bypass (w : Walk h j (l ++ (xs ++ r))) (nd : (l ++ (xs ++ r)).Nodup) :
    Walk (updField h l.getLast? j (front r)) j (l ++ r) := by
  induction l with
  | nil => rw [List.getLast?_nil,updField_none];exact suffix_path w
  | cons x ys ih =>
    obtain ⟨⟨q,lk,hh⟩,rest⟩ := w
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    cases ys with
    | nil =>
      refine ⟨⟨_,updField_lookup_self _ _ lk,Function.update_self ..⟩,?_⟩
      apply (suffix_path (xs:=xs) rest).update
      exact .inr fun y m e => fresh (List.mem_append_right [] (List.mem_append_right xs
        ((show y = x from (Option.some.inj e).symm) ▸ m)))
    | cons y ys =>
      have eq : (x::y::ys).getLast? = (y::ys).getLast? := by simp
      rw [eq]
      have diff : (y::ys).getLast? ≠ some x := fun e =>
        fresh (List.mem_append_left _ (List.mem_of_getLast? e))
      exact ⟨⟨q,(updField_lookup_ne _ _ diff).trans lk,hh⟩,ih rest unique⟩

def line (h : Heap) (xs : List ℕ) := Walk h 8 xs ∧ Walk h 7 xs.reverse

def gap (h : Heap) (l r : List ℕ) :=
  updField (updField h l.getLast? 8 (front r)) r.head? 7 (optPtr l.getLast?)

theorem cut_line (w : line h (l ++ (xs ++ r))) (nd : (l ++ (xs ++ r)).Nodup) :
    line (gap h l r) (l ++ r) := by
  refine ⟨(bypass w.1 nd).update _ (.inl (by decide)),?_⟩
  have rev := w.2
  have uniq := List.nodup_reverse.mpr nd
  simp only [List.reverse_append,List.append_assoc] at rev uniq
  have post := bypass (rev.update (front r) (.inl (by decide : (7 : Fin 10) ≠ 8))
    (p:=l.getLast?)) uniq
  simpa only [List.getLast?_reverse,front,List.head?_reverse,List.reverse_append,gap] using post

def bridge : Step 124 10 := .seq (optionalWrite 7 8 6) (optionalWrite 6 7 7)

theorem bridge_exec (sp : Split s.heap h f) (path : Walk h 8 (l ++ (xs ++ r)))
    (nil : s.reg 0 = .nil) (before : s.reg 7 = optPtr l.getLast?) (after : s.reg 6 = front r) :
    ∃ t, bridge.exec s = some t ∧ Split t.heap (gap h l r) f ∧ t.reg = s.reg := by
  have a (k) (e : l.getLast? = some k) := path.member (List.mem_append_left _ (List.mem_of_getLast? e))
  have b (k) (e : r.head? = some k) := path.member
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_head? e)))
  have mem (k) (m : k ∈ h) : k ∈ s.heap.keys := by
    rw [sp.eq,Finmap.mem_keys];exact Finmap.mem_union.mpr (.inl m)
  let u := {s with heap := updField s.heap l.getLast? 8 (front r)}
  have one := optional_exec (s:=s) (x:=7) (y:=6) 8 nil before (q:=r.head?) after
    (fun k e => mem k (a k e))
  have two := optional_exec (s:=u) (x:=6) (y:=7) 7 nil (p:=r.head?) after before
    (fun k e => by simpa [u] using mem k (b k e))
  refine ⟨{s with heap := gap s.heap l r},?_,(sp.poke a _ _).poke (fun k e => ?_) _ _,rfl⟩
  · rw [bridge,Step.exec,one,Option.bind_some];exact two
  rw [← Finmap.mem_keys,updField_keys,Finmap.mem_keys]
  exact b k e

end Extract

end DCH.Unified.Merger.SpineCore
