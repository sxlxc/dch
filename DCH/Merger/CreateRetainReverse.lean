module

public import DCH.Merger.CreateRetainHeld
import Mathlib.Tactic

/-! Reinterpret the saved reverse archive after installing cuts on its own outer chain. The lists of search tokens and all their row counts are unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical.Preserves
variable {N : Finset Shortcut} (keep : Preserves S T H N E)
local notation "Next" => SiteEnd S T N
local notation "U" => discretize T H
local notation "D" => discretize T N

open ArchiveSpace

variable {G : Finset Shortcut} {bs : List (SiteBand T S G)}

def heldCode (b : HeldSegment T H tab) :=
  (b.a.point,b.b.point,ReverseWing.tokens b.cells)

structure SameReverse (old : Opposite (K:=H) tab bs) (now : Opposite (K:=N) tab bs) : Prop where
  codes : now.blocks.map heldCode=old.blocks.map heldCode
  volume : (now.blocks.map (fun z => heldVolume z.cells))=(old.blocks.map (fun z => heldVolume z.cells))
  energy : now.energy=old.energy
  origins : now.selections.image PointCertificate.origin=old.selections.image PointCertificate.origin
  marked : endMarks now.ends=endMarks old.ends

include keep in
theorem renew (old : Opposite (K:=H) tab bs) (all_ : endMarks old.ends⊆E) :
    ∃now : Opposite (K:=N) tab bs,SameReverse old now := by
  induction old with
  | done => exact ⟨.done,rfl,rfl,rfl,rfl,by simp [Opposite.ends,endMarks]⟩
  | forward p q tail ih =>
    obtain ⟨now,ok⟩ := ih all_
    exact ⟨.forward p q now,ok.codes,ok.volume,ok.energy,ok.origins,ok.marked⟩
  | reverse e f a b lo hi cells tail ih =>
    rw [Opposite.ends,cells.full_names,endMarks_union] at all_
    obtain ⟨left,right⟩ := Finset.union_subset_iff.mp all_
    obtain ⟨now,ok⟩ := ih right
    obtain ⟨next,code,cost,size,names,marks⟩ := keep.held cells left
    change HeldSites tab (.equality (keep.equality a)) (.equality (keep.equality b)) at next
    have first : (keep.equality a).point=e.point := lo
    have last_ : (keep.equality b).point=f.point := hi
    refine ⟨.reverse _ _ (keep.equality a) (keep.equality b) first last_ next now,?_,?_,?_,?_,?_⟩
    · rw [Opposite.blocks,Opposite.blocks,List.map_cons,List.map_cons,ok.codes]
      exact congrArg (fun t => (a.point,b.point,t) :: tail.blocks.map heldCode) code
    · exact congrArg₂ List.cons size ok.volume
    · exact congrArg₂ Nat.add cost ok.energy
    · rw [Opposite.reverse_origins,Opposite.reverse_origins]
      exact congrArg₂ (· ∪ ·) names ok.origins
    · rw [Opposite.ends,Opposite.ends,next.full_names,cells.full_names,endMarks_union,endMarks_union]
      exact congrArg₂ (· ∪ ·) marks ok.marked

variable {x y : SiteEnd T S G} {other : CandidateTable T} {s : Sites other x y}
  {old : Opposite (K:=H) tab s.bands} {now : Opposite (K:=N) tab s.bands}

theorem SameReverse.space (ok : SameReverse old now) :
    ArchiveSpace.volume s now=ArchiveSpace.volume s old := by
  have length := congrArg List.length ok.codes
  simp only [List.length_map] at length
  rw [ArchiveSpace.volume,ArchiveSpace.volume,length,ok.volume]

theorem SameReverse.fields (ok : SameReverse old now) :
    GuardIndex.fields now.selections now.crossings=GuardIndex.fields old.selections old.crossings := by
  rw [←now.marker_fields,←old.marker_fields,ok.marked]

end Historical.Preserves

end DCH.Merger
