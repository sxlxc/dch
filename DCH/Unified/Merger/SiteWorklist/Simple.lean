module

public import DCH.Unified.Merger.SiteWorklist.Engine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Active DCH.Merger Set
variable {S T U : Finset Point} {H K : Finset Shortcut} {read : Decoder S T H}
  {d : Atlas S T H} {base f : Rows 10} {xs ys : List Site} {bill : ℕ} {l r : ℝ}

inductive Simple (d : Atlas S T H) (base : Rows 10) : List Site → List Site → Prop
  | done : Simple d base [] []
  | ray {x xs ys} {e : Ray.Exit} (st : e.Stored base x)
      (more : Simple d base (e.update x::xs) ys) : Simple d base (x::xs) ys
  | finish {x xs ys w} (clear : Nonempty (SlabWitness S T H (d.left x).toRight (d.right x).toLeft))
      (more : Simple d base xs ys) : Simple d base (x::xs) (archived x w::ys)
  | probe {x xs ys kids bands} (ch : Change base x kids bands)
      (more : Simple d base (kids++xs) ys) : Simple d base (x::xs) (bands++ys)

theorem Active.History.simple (tr : History read base xs f ys bill)
    (pol : ∀ x ∈ xs, x.cell.polarity = true) :
    f = base ∧ Simple (read base) base xs ys ∧ ∀ y ∈ ys, y.cell.polarity = true := by
  induction tr with
  | done => exact ⟨rfl,.done,by simp⟩
  | @step g x act k kids bands todo h rest cost m mv mode _ fee more ih =>
    have top := pol x List.mem_cons_self
    have tail : ∀ x ∈ todo, x.cell.polarity = true := fun x hx => pol x (.tail _ hx)
    cases mv with
    | reopen | far | hit => simp [Permitted,top] at mode
    | @ray e ready =>
      have p : (e.update x).cell.polarity = true := by
        cases a : e.back <;> simp [Ray.Exit.update,a,top]
      obtain ⟨eq,tr,out⟩ := ih (by simp [p];exact tail)
      exact ⟨eq,.ray ready tr,out⟩
    | terminal gap =>
      obtain ⟨eq,tr,out⟩ := ih tail
      exact ⟨eq,.finish gap tr,by simp [archived,top];exact out⟩
    | probe ch =>
      have h₁ : ∀ y ∈ kids, y.cell.polarity = true := by
        cases ch <;> simp [childL,childR,top]
      have h₂ : ∀ y ∈ bands, y.cell.polarity = true := by
        cases ch <;> simp [paused,top]
      obtain ⟨eq,tr,out⟩ := ih (fun y m => (List.mem_append.mp m).elim (h₁ y) (tail y))
      exact ⟨eq,.probe ch tr,fun y m => (List.mem_append.mp m).elim (h₂ y) (out y)⟩

theorem Simple.partition (tr : Simple d base xs ys) (u v : List Site) (eq : xs = u++v) :
    ∃ a b, ys = a++b ∧ Simple d base u a ∧ Simple d base v b := by
  induction tr generalizing u v with
  | done => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨[],[],rfl,.done,.done⟩
  | ray st more ih =>
    cases u with
    | nil => simp at eq;subst v;exact ⟨[],_,rfl,.done,.ray st more⟩
    | cons x u =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨a,b,e,left,right⟩ := ih (_::u) v rfl
      exact ⟨a,b,e,.ray st left,right⟩
  | finish gap more ih =>
    cases u with
    | nil => simp at eq;subst v;exact ⟨[],_,rfl,.done,.finish gap more⟩
    | cons x u =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨a,b,rfl,left,right⟩ := ih u v rfl
      exact ⟨_::a,b,rfl,.finish gap left,right⟩
  | @probe x xs ys kids bands ch more ih =>
    cases u with
    | nil => simp at eq;subst v;exact ⟨[],_,rfl,.done,.probe ch more⟩
    | cons x u =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨a,b,e,left,right⟩ := ih (kids++u) v (by simp)
      exact ⟨bands++a,b,by simp [e],.probe ch left,right⟩

end DCH.Unified.Merger.SiteWorklist
