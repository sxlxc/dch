module

public import DCH.Unified.Merger.SiteWorklist.Retained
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

open Harvest Inversion

theorem Harvest.Usable.grow {x : Site} (h : Usable base x) (inc : Seed.Contains base f) :
    Usable f x := by
  intro p
  obtain ⟨c,n,a,b,⟨i,l,r⟩,⟨j,e,k⟩⟩ := h p
  exact ⟨c,n,a,b,⟨i,l,inc _ _ r⟩,⟨j,e,inc _ _ k⟩⟩

theorem Active.History.usable (tr : History read base xs f ys bill)
    (pol : ∀ x ∈ xs, x.cell.polarity = false) : ∀ y ∈ ys, Usable f y := by
  induction tr with
  | done => simp
  | @step g x act k kids bands todo h rest cost m mv mode rows fee more ih =>
    have top := pol x List.mem_cons_self
    have good : ∀ y ∈ kids, y.cell.polarity = false := by
      cases mv with
      | @ray e st => cases b : e.back <;> simp [Ray.Exit.update,b,top]
      | reopen _ _ _ _ rel => cases rel <;> simp [survivor,childL,childR,top]
      | probe ch => cases ch <;> simp [childL,childR,top]
      | hit => simp [Inversion.residual]
      | terminal | far => simp
    intro y hy
    rcases List.mem_append.mp hy with m|m
    · apply Usable.grow _ more.ownership.1
      obtain ⟨a,b,⟨i,l,r⟩,⟨j,e,t⟩⟩ := rows
      have inc := mv.grow
      cases mv with
      | ray | reopen => simp at m
      | terminal => simp at m;subst y;simp [Usable,archived,top]
      | probe ch =>
        cases ch with
        | split => simp at m
        | pause => simp at m;subst y;simp [Usable,paused,top]
      | @far back u is ds price ctx data eq tr =>
        simp at m;subst y
        intro _
        refine ⟨rfl,rfl,a,b,⟨i,?_,r⟩,⟨j,?_,t⟩⟩ <;>
          cases back <;> simp [fragment,cut,ctx.left,ctx.right,l,e]
      | @hit back u is zs ds q price ctx data eq tr live fresh =>
        simp at m;subst y
        intro _
        cases back
        · exact ⟨rfl,rfl,a,contact u,⟨i,ctx.left.trans l,inc _ _ r⟩,
            ⟨freshId u,rfl,Finmap.lookup_insert ..⟩⟩
        exact ⟨rfl,rfl,contact u,b,⟨freshId u,rfl,Finmap.lookup_insert ..⟩,
          ⟨j,ctx.right.trans e,inc _ _ t⟩⟩
    exact ih (fun z hz => (List.mem_append.mp hz).elim (good z) (fun h => pol _ (.tail _ h))) y m

end DCH.Unified.Merger.SiteWorklist
