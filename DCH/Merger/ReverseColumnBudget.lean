module

public import DCH.Merger.ReestablishFringeInput
public import DCH.Merger.ReestablishOpening
public import DCH.Merger.ReestablishEditedPotential
public import DCH.Merger.SpliceSecondPaid
import Mathlib.Tactic

/-! Pay for materializing the opposite-facing temporary split arrays
at reverse streaks. Reuse the old marker bound and only the part of
the point potential that is independent of selection. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical

variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
  {v : SpliceView} {l r : Point} {a b p q : SiteEnd S V G} {all : Sites table a b}
  {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}

def columnPotential (S V : Finset Point) := certificatePotential S V ∅ ∅ 0

theorem columnPotential_swap (S V : Finset Point) : columnPotential S V=columnPotential V S := Nat.add_comm ..

theorem columnPotential_le (S V : Finset Point) : columnPotential S V≤(S.card+V.card)*3 :=
  certificatePotential_le ..

theorem FringeInput.column_budget (h : FringeInput s prior v l r T)
    {bands core : List (SiteBand S T G)}
    (tile : SiteBand.Tiling (discretize T G) p.point.1 q.point.1 bands) (part : core.Sublist bands)
    (short : s.live.cuts.length≤26) :
    (core.map (SiteBand.reverseColumns (UpperChain (discretize S K)))).sum+columnPotential S T ≤
      columnPotential S V+3*v.fresh.length+180 := by
  have cuts (k : Shortcut) (mk : k∈G) := (h.cuts k mk).shrink (Subset.rfl : upperClosure S⊆_) h.shrink
  have rev (k : Shortcut) (mk : k∈K) := (h.rev k mk).shrink h.shrink (Subset.rfl : upperClosure S⊆_)
  have forward := RoofSite.on_domains h.gp h.dis cuts h.domain
  have reverse := RoofSite.on_domains (Finset.union_comm S T ▸ h.gp) h.dis.symm rev
    (fun x m => (h.domain x m).symm)
  have scan := second_reserve tile forward reverse cuts rev h.rev (fun x m => (h.domain x m).1) ∅ ∅ 0
  have prior_ := old_columns_le (K:=K) (V:=V) tile
  have before := s.live.old_columns h.reverseSpaced h.marks h.oldGP h.oldDis
  have ten := s.live.ten_markers h.edit h.left h.right (Sites.choice_wings s h.left h.right h.first h.last)
    prior.selections h.reverseApart _ h.belongs
  have first_ := settle S T V ∅ ∅ 0 p.point.1 q.point.1 h.shrink (by simp)
  have next := settle_edited (S:=S) h.edit h.shrink ∅ ∅ ∅ 0 (by simp)
  simp only [Finset.empty_inter,Finset.sum_empty,Nat.add_zero] at next
  have less := (part.map (SiteBand.reverseColumns (UpperChain (discretize S K)))).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  unfold columnPotential certificatePotential
  omega

end DCH.Merger.Historical
