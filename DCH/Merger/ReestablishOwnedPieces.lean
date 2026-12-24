module

public import DCH.Merger.ReestablishReverseLedger
public import DCH.Merger.HeldSegments
import Mathlib.Tactic

/-! Split a represented pair of certificates at a known forward band
boundary, retaining the identities and energy of the original reverse
cells. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical
variable {S V : Finset Point} {G K : Finset Shortcut} {oldTable : CandidateTable V} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G

theorem Opposite.append_ends {A B : List (SiteBand S V G)} (s : Opposite (K:=K) oldTable A) (t : Opposite (K:=K) oldTable B) : (s.append t).ends=s.ends∪t.ends := by
  induction s with
  | done => simp [append,ends]
  | forward _ _ _ ih => exact ih
  | reverse i j a b x y cells tail ih => simp only [append,ends,ih,Finset.insert_union,Finset.union_assoc]

theorem Opposite.split_exact {A B : List (SiteBand S V G)} (prior : Opposite (K:=K) oldTable (A++B)) :
    ∃ (s : Opposite (K:=K) oldTable A) (t : Opposite (K:=K) oldTable B), prior=s.append t := by
  induction A with
  | nil => exact ⟨.done,prior,rfl⟩
  | cons b A ih =>
    cases prior with
    | forward p q prior => obtain ⟨s,t,rfl⟩ := ih prior; exact ⟨.forward p q s,t,rfl⟩
    | reverse i j a b x y cells prior => obtain ⟨s,t,rfl⟩ := ih prior; exact ⟨.reverse i j a b x y cells s,t,rfl⟩

theorem Opposite.transport {A B : List (SiteBand S V G)} (eq : A=B) (prior : Opposite (K:=K) oldTable A) :
    (eq ▸ prior : Opposite (K:=K) oldTable B).energy=prior.energy ∧ (eq ▸ prior : Opposite (K:=K) oldTable B).ends=prior.ends := by subst B; exact ⟨rfl,rfl⟩

namespace Historical

theorem Sites.Local.cut_archive {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (prior : Opposite (K:=K) oldTable all.bands) :
    ∃ (head : Opposite (K:=K) oldTable s.before.bands) (mid : Opposite (K:=K) oldTable s.live.bands) (tail : Opposite (K:=K) oldTable s.after.bands),
      prior.blocks=head.blocks++(mid.blocks++tail.blocks) ∧
      prior.energy=head.energy+mid.energy+tail.energy ∧ prior.ends=head.ends∪mid.ends∪tail.ends := by
  have shape := congrArg Sites.bands s.same
  rw [Sites.append_bands,Sites.append_bands] at shape
  obtain ⟨head,rest,first⟩ := (shape ▸ prior).split_exact
  obtain ⟨mid,tail,rfl⟩ := rest.split_exact
  obtain ⟨amount,names⟩ := Opposite.transport shape prior
  have blocks := Opposite.blocks_cast shape.symm prior
  rw [first,Opposite.append_blocks,Opposite.append_blocks] at blocks
  rw [first,Opposite.append_energy,Opposite.append_energy] at amount
  rw [first,Opposite.append_ends,Opposite.append_ends] at names
  exact ⟨head,mid,tail,blocks.symm,by omega,by simpa only [Finset.union_assoc] using names.symm⟩

end Historical
end DCH.Merger
