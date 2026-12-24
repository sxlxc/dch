module
public import DCH.Unified.Merger.SpineCore.CutTags
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Ends
open DisjointCoreCreate.Bridge

def update (h : Heap) (a b : Loc) :=
  if a.shortcut = b.shortcut then h else
    updField (updField h b.shortcut 8 (.ptr a.cache)) a.shortcut 9 (.ptr b.cache)

def sweep (h : Heap) : List Loc → Heap
  | a::b::vs => sweep (update h a b) (b::vs)
  | _ => h

variable {h : Heap} {i : ℕ} {r : Row} {a b : Loc} {vs : List Loc}
  {P : Loc → Loc → Prop}

theorem seen_cons : Seen (a::b::vs) P ↔ P a b ∨ Seen (b::vs) P := by
  constructor
  · rintro ⟨v,w,⟨(_|⟨z,pre⟩),post,eq⟩,hit⟩
    · simp only [List.nil_append,List.cons.injEq] at eq
      exact .inl (by rw [eq.1,eq.2.1];exact hit)
    exact .inr ⟨_,_,⟨pre,post,(List.cons.inj eq).2⟩,hit⟩
  rintro (m|⟨v,w,⟨pre,post,eq⟩,hit⟩)
  · exact ⟨a,b,⟨[],vs,rfl⟩,m⟩
  exact ⟨v,w,⟨a::pre,post,congrArg (a::·) eq⟩,hit⟩

theorem write (lk : h.lookup i = some r) (p : Option ℕ) (j : Fin 10) (v : Word) :
    (updField h p j v).lookup i =
      some (if p = some i then Function.update r j v else r) := by
  split
  next e => rw [e];exact updField_lookup_self _ _ lk
  next e => exact (updField_lookup_ne _ _ e).trans lk

theorem change_row (lk : h.lookup i = some r) (a b : Loc) :
    ∃ q, (update h a b).lookup i = some q ∧
      q 8 = (if enter i a b then .ptr a.cache else r 8) ∧
      q 9 = (if leave i a b then .ptr b.cache else r 9) := by
  unfold update
  split
  next e => exact ⟨_,lk,by simp [enter,e],by simp [leave,e]⟩
  next e =>
    refine ⟨_,write (write lk _ _ _) _ _ _,?_⟩
    simp only [enter,leave,Ne,e,not_false_eq_true,true_and]
    split_ifs <;> exact ⟨rfl,rfl⟩

def Result (vs : List Loc) (P : Loc → Loc → Prop) (out : Loc → Loc → Word)
    (before after_ : Word) :=
  (¬Seen vs P ∧ after_ = before) ∨ Seen vs (fun a b => P a b ∧ after_ = out a b)

theorem prepend {v w : Word} {out : Loc → Loc → Word}
    (tail : Result (b::vs) P out (if P a b then out a b else v) w) :
    Result (a::b::vs) P out v w := by
  unfold Result at *
  rw [seen_cons,seen_cons]
  rcases tail with ⟨off,e⟩|hit
  · by_cases yes : P a b
    · exact .inr (.inl ⟨yes,e.trans (ite_eq_left yes)⟩)
    exact .inl ⟨not_or.mpr ⟨yes,off⟩,e.trans (ite_eq_right yes)⟩
  exact .inr (.inr hit)

theorem sweep_row {h : Heap} {r : Row} (lk : h.lookup i = some r) (vs : List Loc) :
    ∃ q, (sweep h vs).lookup i = some q ∧
      Result vs (enter i) (fun a _ => .ptr a.cache) (r 8) (q 8) ∧
      Result vs (leave i) (fun _ b => .ptr b.cache) (r 9) (q 9) := by
  match vs with
  | [] | [_] =>
    refine ⟨r,lk,.inl ⟨?_,rfl⟩,.inl ⟨?_,rfl⟩⟩ <;>
      rintro ⟨_,_,⟨l,u,e⟩,_⟩ <;> have := congrArg List.length e <;> simp at this <;> omega
  | a::b::vs =>
    obtain ⟨_,rd,l,t⟩ := change_row lk a b
    obtain ⟨q,m,x,y⟩ := sweep_row rd (b::vs)
    rw [l] at x
    rw [t] at y
    exact ⟨q,m,prepend x,prepend y⟩

theorem sweep_off {h : Heap} {vs : List Loc} (off : ∀ v ∈ vs, v.shortcut ≠ some i) :
    (sweep h vs).lookup i = h.lookup i := by
  match vs with
  | [] | [_] => rfl
  | a::b::vs =>
    rw [sweep,sweep_off (vs:=b::vs) (fun v m => off v (.tail _ m)),update]
    split
    · rfl
    rw [updField_lookup_ne _ _ (off a (by simp)),updField_lookup_ne _ _ (off b (by simp))]

end Ends

end DCH.Unified.Merger.SpineCore.Init
