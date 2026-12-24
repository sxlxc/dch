module

public import DCH.Merger.CreateRetainJoin
public import DCH.Merger.MarkerScheduleHeld
import Mathlib.Tactic

/-! A reverse streak keeps the entire sequence of endpoint and splitter tokens. It occupies the same number of archive rows and has the same potential. -/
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

theorem end_origins (p : Endpoint) (m : p.marks⊆E) :
    endOrigins (keep.site p m)=endOrigins p := by cases p <;> rfl

theorem at_end {s : HeldSites tab p q} (h : endMarks s.ends⊆E)
    (m : r∈s.ends) : r.marks⊆E :=
  fun _ z => h (Finset.mem_biUnion.mpr ⟨r,m,z⟩)

theorem signal_site (p : Endpoint) (m : p.marks⊆E) :
    signal (keep.site p m)=signal p := by cases p <;> rfl

theorem held (s : HeldSites tab p q) (h : endMarks s.ends⊆E) :
    ∃t : HeldSites tab (keep.site p (at_end h s.first_end)) (keep.site q (at_end h s.last_end)),
      ReverseWing.tokens t=ReverseWing.tokens s ∧ t.energy=s.energy ∧ heldVolume t=heldVolume s ∧
      t.origins=s.origins ∧ endMarks t.ends=endMarks s.ends := by
  induction s with
  | done p =>
    refine ⟨.done _,rfl,rfl,rfl,rfl,?_⟩
    simp only [HeldSites.ends,endMarks,Finset.singleton_biUnion,keep.markers]
  | @step p q r c tail ih =>
    have next : endMarks tail.ends⊆E := by
      intro z mz
      obtain ⟨e,me,m⟩ := Finset.mem_biUnion.mp mz
      exact h (Finset.mem_biUnion.mpr ⟨e,Finset.mem_insert_of_mem me,m⟩)
    have mp := at_end h (HeldSites.step c tail).first_end
    have mq := at_end next tail.first_end
    obtain ⟨t,tokens,energy,size,origins,marks⟩ := ih next
    obtain ⟨id_,paid,rows⟩ := keep.held_copy mp mq c
    refine ⟨.step (keep.heldCell mp mq c) t,?_,?_,?_,?_,?_⟩
    · rw [ReverseWing.tokens,ReverseWing.tokens,tokens,id_,keep.point,keep.point,keep.signal_site,keep.signal_site]
    · rw [HeldSites.energy,HeldSites.energy,energy,paid]
    · rw [heldVolume,heldVolume,size,rows]
    · rw [HeldSites.step_origins,HeldSites.step_origins,origins,keep.end_origins,keep.end_origins]
    · simp only [HeldSites.ends,endMarks,Finset.biUnion_insert,keep.markers]
      rw [endMarks,endMarks] at marks
      rw [marks]

end Historical.Preserves

end DCH.Merger
