module

public import DCH.Unified.Merger.SiteWorklist.TwoPhase
public import DCH.Unified.Merger.SiteWorklist.SimpleCover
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

open Harvest

def Coherent (read : Decoder S T H) :=
  ∀ g f, Seed.Contains g f → ∀ x a b, Descriptors g x a b →
    (read g).left x = (read f).left x ∧ (read g).right x = (read f).right x

def Clear (d : Atlas S T H) (x : Site) :=
  Nonempty (SlabWitness S T H (d.left x).toRight (d.right x).toLeft)

theorem Active.History.clear (tr : History read base xs f ys bill)
    (keep : Coherent read) (agr : (read f).Agreement f) :
    ∀ y ∈ ys, y.cell.polarity = false → (read f).Fits y → Clear (read f) y := by
  induction tr with
  | done => simp
  | @step g x act k kids bands todo h rest cost m mv mode rows fee more ih =>
    intro y hy pol fit
    rcases List.mem_append.mp hy with mem|mem
    · cases mv with
      | ray | reopen => simp at mem
      | hit | far => simp at mem;subst y;contradiction
      | terminal gap =>
        obtain ⟨a,b,ds⟩ := rows
        obtain ⟨p,q⟩ := keep _ _ more.ownership.1 _ _ _ ds
        rw [p,q] at gap
        simp only [List.mem_singleton] at mem
        subst y
        exact gap
      | probe ch =>
        cases ch with
        | split => simp at mem
        | pause ready covered =>
          simp only [List.mem_singleton] at mem
          subst y
          have fit' : (read h).Fits x := ⟨fit.l,fit.r,fit.pool,fit.order,fit.rows⟩
          exact fit'.gap (agr.tests _ fit' _ (ready.mono more.ownership.1)) covered
    exact ih agr y mem pol fit

theorem Active.History.forward {front : List Site} (tr : History read base xs f ys bill)
    (rel : List.Forall₂ Rel (solids ys) front)
    (keep : Coherent read) (agr : (read f).Agreement f) :
    ∀ y ∈ front, (read f).Fits y → Clear (read f) y := by
  have good : ∀ x ∈ solids ys, (read f).Fits x → Clear (read f) x := by
    intro x hx
    obtain ⟨m,p⟩ := List.mem_filter.mp hx
    exact tr.clear keep agr x m (by simpa using p)
  generalize solids ys = l at good rel
  induction rel with
  | nil => simp
  | @cons x y u v a _ ih =>
    intro z hz fit
    rcases List.mem_cons.mp hz with rfl|mem
    · obtain ⟨w,rfl⟩ := a
      exact good x List.mem_cons_self ⟨fit.l,fit.r,fit.pool,fit.order,fit.rows⟩
    exact ih (fun t m => good _ (.tail _ m)) z mem fit

end DCH.Unified.Merger.SiteWorklist
