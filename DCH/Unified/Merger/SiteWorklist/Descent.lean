module

public import DCH.Unified.Merger.SiteWorklist.Move
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Active
open DCH.Merger Inversion
open FingerTree24Mut (C_pot_del)
variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {valid : Site → Prop} {s : Memory} {x : Site} {xs ys : List Site}

variable {owed : Word → Bool} {act : Action} {kids bands : List Site} {f : Rows 10}

structure Charges (owed : Word → Bool) (base : Rows 10) (x : Site) (a : Action) : Prop where
  due : Guard owed x a
  established : ∀ e : Ray.Exit, e.Stored base x → owed e.established = false
  unused : ∀ i, i ∉ base → owed (.ptr i) = false
  inverted : ∀ b, a = .walk b → marked x b = true → ∀ ds,
    Inputs base x.inner b ds → ∀ is, values is = x.inner →
      ∃ d rest, ds = d::rest ∧ d.advance

theorem shorter {t prev is ds zs k} (w : Walked t prev is ds zs k) :
    zs.length ≤ is.length := by
  induction w with
  | endOfChain => exact le_rfl
  | crossing => exact le_rfl
  | pass _ _ ih => simp;omega

theorem spent {t prev is d ds zs k} (w : Walked t prev is (d::ds) zs k)
    (hit : d.advance) : zs.length < is.length := by
  cases w with
  | crossing _ stop => contradiction
  | pass _ more => simpa only [List.length_cons] using Nat.lt_succ_of_le (shorter more)

theorem walk_length {b : Bool} {u : State} {is zs ds bill}
    (ok : Charges owed base x (.walk b)) (data : Inputs base x.inner b ds)
    (eq : values is = x.inner) (tr : Walked (low u) .nil (order b is) ds (order b zs) bill) :
    zs.length + (marked x b).toNat ≤ x.inner.length := by
  have len := Splitter.ClosedTree.size_eq eq
  rw [←len]
  cases e : marked x b
  · have le := shorter tr
    cases b <;> simpa [order] using le
  obtain ⟨v,rest,rfl,h⟩ := ok.inverted b rfl e ds data is eq
  have lt := spent tr h
  cases b <;> simpa [order] using lt

theorem descent (r : Move d base x act f kids bands) (ok : Charges owed base x act) :
    budget owed kids < score owed x ∧ mass kids + mass bands ≤ weight x + 2 ∧
      f.keys.card ≤ base.keys.card + 1 ∧ bands.reverse = bands := by
  have small (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have ll := small x.leftUsed
  have rr := small x.rightUsed
  cases r with
  | @ray e st =>
    have due : owed (facing x e.back) = true := ok.due
    cases h : e.back <;>
      simp [facing,h,Ray.Exit.update,ok.established e st,budget,score,eligible,mass,weight] at due ⊢ <;>
      simp [due]
  | terminal => simp [budget,score,mass,weight,archived]
  | reopen mode _ _ _ rel =>
    cases rel <;> simp [budget,score,eligible,survivor,childL,childR,mass,weight,mode]
    rename_i i p q j v _ _ _
    have := small (owed v.bound)
    omega
  | far => simp [budget,score,mass,weight,fragment]
  | @hit b u is zs ds q bill ctx data eq tr _ n =>
    have length := walk_length ok data eq tr
    have free : owed (equality u) = false := ok.unused _ n
    have due : owed (facing x b) = true := ok.due
    rw [FingerTree24Mut.keys_insert_card_of_notMem _ (fun m => n (Finmap.mem_keys.mp m))]
    cases b <;> simp [facing,marked,budget,score,mass,weight,Inversion.residual,eligible,values,fragment,
      ctx.left,ctx.right,free] at length due ⊢ <;> simp [due] <;> omega
  | probe ch =>
    cases ch with
    | pause => simp [budget,score,eligible,mass,weight,paused]
    | @split _ _ _ _ _ _ v _ _ _ _ _ _ _ =>
      have := small (owed v.bound)
      simp [budget,score,eligible,childL,childR,mass,weight]
      omega

end Active

end DCH.Unified.Merger.SiteWorklist
