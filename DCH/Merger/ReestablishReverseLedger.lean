module

public import DCH.Merger.ReestablishReverseWing
public import DCH.Merger.ReestablishPatch
import Mathlib.Tactic

/-! The reverse output bank is already included in the measured second
phase. Frame the two wing banks and split the old archive at its actual
localized working interval. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "Band_" => SiteBand S T G

theorem SecondCosts.store {E : Finset Point} {w : EdgeWindows T E} {arr last : ColumnArray (UpperChain T)}
    {F : List Band_} {out : List (List (CertifiedPiece S T G K))} {m effort : ℕ} {trace : StoredSecond w tab arr F last out m}
    (cost : SecondCosts w trace effort) : ∃ s : Opposite (K:=K) tab F, s.energy≤effort := by
  induction cost with
  | done => exact ⟨.done,le_rfl⟩
  | step f t front back ih =>
    obtain ⟨tail,bank⟩ := ih
    cases front with
    | forward arr p q witness => exact ⟨.forward p q tail,bank.trans (Nat.le_add_left ..)⟩
    | backward arr e f a b el fr width lp rp sites run saved all es recorded ordered =>
      have frame := CandidateFrame.start tab _ e.point f.point width.le lp rp
      have prior := run.archives tab (by simpa only [SiteEnd.point,PayloadState.fresh,el,fr] using frame)
      obtain ⟨cells,credit⟩ := saved.held (fun u v h mem => (prior _ _ _ mem).2)
      have charge := credit.trans (congrArg List.sum (run.open_credits (fun _ => rfl)))
      refine ⟨.reverse e f a b el fr cells tail,?_⟩
      change cells.energy+tail.energy≤_
      omega

namespace Historical
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G

theorem Sites.append_bands {a b c : Old} (s : Sites table a b) (t : Sites table b c) : (s.append t).bands=s.bands++t.bands := by
  induction s with | done => rfl | step c tail ih => exact congrArg (List.cons _) (ih t)

theorem Sites.Local.old_reverse {a b p q : Old} {all : Sites table a b} (s : all.Local p q) {oldTable : CandidateTable V}
    (prior : Opposite (K:=K) oldTable all.bands) : ∃ (head : Opposite (K:=K) oldTable s.before.bands) (middle : Opposite (K:=K) oldTable s.live.bands) (tail : Opposite (K:=K) oldTable s.after.bands),
    head.energy+middle.energy+tail.energy=prior.energy := by
  have shape := congrArg Sites.bands s.same
  rw [Sites.append_bands,Sites.append_bands] at shape
  obtain ⟨head,rest,bank⟩ := (shape ▸ prior).split
  obtain ⟨middle,tail,cost⟩ := rest.split
  have transport {A B : List (SiteBand S V G)} (eq : A=B) (s : Opposite (K:=K) oldTable A) : (eq ▸ s : Opposite (K:=K) oldTable B).energy=s.energy := by subst B; rfl
  rw [transport shape prior] at bank
  exact ⟨head,middle,tail,by omega⟩

end Historical
end DCH.Merger
