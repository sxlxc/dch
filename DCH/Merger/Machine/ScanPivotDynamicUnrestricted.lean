module

public import DCH.Merger.Machine.ScanPivotDynamicAssembled
import Mathlib.Tactic

/-! Every issued direct Step determines one complete transition between descriptor books. No restriction is placed on the direction of either guard, or on earlier side changes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open EqualityIndex Overlay Reestablish ReversePatch
variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp handle : ℕ}
  {X : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
  {t : ContactTrace v p L} {book : List Ordinary.Descriptor} {before k u : ℕ}



open Ordinary
variable {f g : List Descriptor} {i j : ℕ}

inductive Transition (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (f g : List Descriptor) (i j : ℕ) :
    {X : Finset Point} → Model I d X → {Y : Inputs} → CallResult (Model Y d X) →
    List Descriptor → List Descriptor → ℕ → ℕ → ℕ → Prop
  | short {X : Finset Point} {v : Model I d X} {Y : Inputs} {out : CallResult (Model Y d X)}
      (skip : Skip I d p L reuse csp v out) :
    Transition I d p L reuse csp f g i j v out f g i j 0
  | contact {lo hi : Point} {v : Model I d (I.side (!d)).toFinset}
      (read_ : (v.read (v.loc p)).ret=some p)
      (diff : (v.test (v.loc p) L).ret=false)
      (t : ContactTrace v p L) (steps : t.Runs (v.loc p) lo hi reuse)
      (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
      (cuts : Direct.Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store v.fixed.tags
        t.entry.guide.contacts v.fixed.ports)
      {f' g' i' j' x y}
      (up : Front t f f' x i') (down : Assembled t lo hi reuse g g' y)
      (complete : Deep t.next g' j') :
    Transition I d p L reuse csp f g i j v (v.finish (v.loc p) L reuse (t.result lo hi))
      f' g' i' j' (x+y)

variable {U : Inputs} {ans : CallResult (Model U d X)}

theorem Transition.step {f' g' : List Descriptor} {i' j' : ℕ}
    (run : Transition I d p L reuse csp f g i j w ans f' g' i' j' k) : w.Step (w.loc p) L reuse csp ans := by
  cases run with
  | short skip => exact skip.step
  | contact read_ diff t steps phase cuts =>
    exact .splice read_ diff (Metered.entry_spec _ _ _ _ _).1 (.inl (.run t steps phase cuts))

private theorem contact_step
    (prior : v.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (step : v.Step (v.loc p) L reuse csp (v.finish (v.loc p) L reuse (t.result lo hi)))
    (after : t.next.Valid) (call : t.Runs (v.loc p) lo hi reuse)
    (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
    (written : Direct.Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store
      v.fixed.tags t.entry.guide.contacts v.fixed.ports)
    (left : Fore v f i) (right : Deep v g j) :
    ∃a b m n x y,Front t f a x m ∧ Assembled t lo hi reuse g b y ∧
      Fore t.next a m ∧ Deep t.next b n ∧
      x+y+m+n≤ i+j+20076*(v.finish (v.loc p) L reuse (t.result lo hi)).time := by
  obtain ⟨_,_,_,up,first,cost⟩ := front prior after call written left
  obtain ⟨_,_,_,down,last,bill⟩ := assembled prior legal gone step after call phase written right
  have amount : t.scans.forward+t.scans.reverse≤(t.result lo hi).time := by
    change _≤t.work lo hi
    unfold ContactTrace.work Outcome.work
    omega
  obtain ⟨_,_,_,_,_,stored_,allowance⟩ := step.candidates prior legal gone
  rw [stored_.time] at allowance
  refine ⟨_,_,_,_,_,_,up,down,first,last,?_⟩
  rw [Model.finish] at allowance ⊢
  dsimp only at allowance ⊢
  omega

theorem transition (step : w.Step (w.loc p) L reuse csp ans)
    (prior : w.Valid) (legal : LegalReplace I d p L) (after : ans.state.Valid)
    (first : Fore w f i) (last : Deep w g j) :
    ∃a b m n k,Transition I d p L reuse csp f g i j w ans a b m n k ∧
      Fore ans.state a m ∧ Deep ans.state b n ∧ k+m+n≤ i+j+20076*ans.time := by
  cases step with
  | keep same => exact ⟨_,_,_,_,_,.short (.keep _ same),first,last,by omega⟩
  | @splice q left right out pivot diff entry call =>
    have found := (prior.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
    have same := Option.some.inj (pivot.symm.trans found)
    subst q
    have gone : p∉L := by
      have eq := prior.test legal
      rw [diff] at eq
      exact of_decide_eq_false eq.symm
    rcases call with hit|miss
    · cases hit with
      | run t steps phase cuts =>
        obtain ⟨_,_,_,_,_,_,up,down,a,b,cost⟩ :=
          contact_step prior legal gone
            (.splice pivot diff entry (.inl (.run t steps phase cuts))) after steps phase cuts first last
        exact ⟨_,_,_,_,_,.contact pivot diff t steps phase cuts up down b,a,b,cost⟩
    · cases miss with
      | run t steps source bridge =>
        have s := Skip.quiet (csp:=csp) t gone pivot diff steps source bridge
        obtain ⟨a,b⟩ := s.both prior legal after first last.stored
        exact ⟨_,_,_,_,_,.short s,a,s.deep last b,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
