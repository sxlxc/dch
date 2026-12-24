module

public import DCH.IntervalTree.Search
import Mathlib.Tactic

/-! Logical contents of the secondary structures in §§3.6.2–3.6.3.
A line has one physical owner; its canonical node comes from its chunk.
Cleaning a node affects actual owners and may send lines to other nodes. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Set Envelope

variable {ν : Type*}

abbrev Owners (ν : Type*) := Point → Option ν

/-- Block activities may shrink on joining and grow on deletion. The canonical
node spans the chunk and therefore the activity of each of its lines. -/
def SpansActive (live : Finset Point) (span : ν → Set ℝ) (I : Point → Set ℝ) (owner : Owners ν) : Prop :=
  ∀ a ∈ live, (I a).Nonempty → ∃ u, owner a = some u ∧ I a ⊆ span u

/-- A join can leave all lines in place, even those becoming superfluous. -/
theorem spans_join {live : Finset Point} {owner : Owners ν} {span : ν → Set ℝ} {old new : Point → Finset Point}
    (h : SpansActive live span (fun a => activity (old a) a) owner)
    (joined : ∀ a ∈ live, old a ⊆ new a) : SpansActive live span (fun a => activity (new a) a) owner := by
  intro a ha hn
  have sub := activity_antitone (joined a ha) a
  obtain ⟨u,hu,hs⟩ := h a ha (hn.mono sub)
  exact ⟨u,hu,sub.trans hs⟩

/-- Choose the owner's post-deletion location. A surviving, adequate
physical node keeps its line, even after the chunk's canonical node changes. -/
def repairOwner (span : ν → Set ℝ) (I : Point → Set ℝ) (actual canonical : Owners ν)
    (a : Point) : Option ν := by
  classical
  exact if (I a).Nonempty then
    match actual a with
    | none => canonical a
    | some u => if I a ⊆ span u then some u else canonical a
  else actual a

theorem spans_repair {live : Finset Point} {actual canonical : Owners ν} {span : ν → Set ℝ} {I : Point → Set ℝ}
    (hc : SpansActive live span I canonical) : SpansActive live span I (repairOwner span I actual canonical) := by
  classical
  intro a haLive h
  obtain ⟨u,hu,hs⟩ := hc a haLive h
  cases ha : actual a with
  | none => exact ⟨u,by simp [repairOwner,h,ha,hu],hs⟩
  | some v =>
    by_cases fits : I a ⊆ span v
    · exact ⟨v,by simp [repairOwner,h,ha,fits],fits⟩
    · exact ⟨u,by simp [repairOwner,h,ha,fits,hu],hs⟩

theorem repair_unchanged {actual canonical : Owners ν} {span : ν → Set ℝ} {I : Point → Set ℝ}
    {a : Point} {u : ν} (ha : actual a = some u) (fits : I a ⊆ span u) :
    repairOwner span I actual canonical a = some u := by
  classical
  by_cases h : (I a).Nonempty <;> simp [repairOwner,h,ha,fits]

variable [DecidableEq ν]

/-- An owner is cleaned when more than half its occupants are exceptional.
Inactive superfluous lines have no canonical node. -/
def occupants (S : Finset Point) (owner : Owners ν) (u : ν) :=
  S.filter fun a => owner a = some u

def exceptional (S : Finset Point) (actual canonical : Owners ν) (u : ν) :=
  (occupants S actual u).filter fun a => canonical a ≠ some u

def settled (S : Finset Point) (actual canonical : Owners ν) (u : ν) :=
  (occupants S actual u).filter fun a => canonical a = some u

theorem partition_card (S : Finset Point) (actual canonical : Owners ν) (u : ν) :
    (settled S actual canonical u).card + (exceptional S actual canonical u).card =
      (occupants S actual u).card :=
  Finset.card_filter_add_card_filter_not _

def Dirty (S : Finset Point) (actual canonical : Owners ν) (u : ν) : Prop :=
  (settled S actual canonical u).card < (exceptional S actual canonical u).card

/-- Batched cleaning. All decisions refer to the pre-clean counts. An arriving
line settles at its canonical owner and cannot cause another node to become dirty. -/
def cleanOwners (dirty : ν → Prop) [DecidablePred dirty] (actual canonical : Owners ν)
    (a : Point) : Option ν :=
  match actual a with
  | none => none
  | some u => if dirty u then canonical a else some u

omit [DecidableEq ν] in
theorem spans_clean {live : Finset Point} (dirty : ν → Prop) [DecidablePred dirty] {actual canonical : Owners ν}
    {span : ν → Set ℝ} {I : Point → Set ℝ}
    (ha : SpansActive live span I actual) (hc : SpansActive live span I canonical) :
    SpansActive live span I (cleanOwners dirty actual canonical) := by
  intro p hLive hp
  obtain ⟨u,hu,hs⟩ := ha p hLive hp
  by_cases hd : dirty u
  · obtain ⟨v,hv,hf⟩ := hc p hLive hp
    exact ⟨v,by simp [cleanOwners,hu,hd,hv],hf⟩
  · exact ⟨u,by simp [cleanOwners,hu,hd],hs⟩

theorem settled_clean (S : Finset Point) (dirty : ν → Prop) [DecidablePred dirty]
    (actual canonical : Owners ν) (u : ν) :
    settled S actual canonical u ⊆ settled S (cleanOwners dirty actual canonical) canonical u := by
  intro p hp
  simp only [settled,occupants,Finset.mem_filter] at hp ⊢
  exact ⟨⟨hp.1.1,by simp [cleanOwners,hp.1.2,hp.2]⟩,hp.2⟩

theorem exceptional_clean (S : Finset Point) (dirty : ν → Prop) [DecidablePred dirty]
    (actual canonical : Owners ν) (u : ν) :
    exceptional S (cleanOwners dirty actual canonical) canonical u =
      if dirty u then ∅ else exceptional S actual canonical u := by
  ext a
  by_cases hd : dirty u <;> simp only [hd,ite_true,ite_false,exceptional,occupants,
    Finset.mem_filter,Finset.notMem_empty,iff_false]
  all_goals cases ha : actual a with
    | none => simp [cleanOwners,ha]
    | some v =>
      by_cases hv : dirty v
      all_goals by_cases he : v = u
      all_goals simp_all [cleanOwners]

/-- Every actual node satisfies the paper's half-density condition after one batch. -/
theorem clean_density (S : Finset Point) (actual canonical : Owners ν) (u : ν) :
    let dirty := Dirty S actual canonical
    let next := @cleanOwners ν dirty (Classical.decPred dirty) actual canonical
    (occupants S next u).card ≤ 2 * (settled S next canonical u).card := by
  classical
  dsimp only
  let d := Dirty S actual canonical
  let next := cleanOwners d actual canonical
  change (occupants S next u).card ≤ 2*(settled S next canonical u).card
  have h := partition_card S next canonical u
  have he := exceptional_clean S d actual canonical u
  have hs := Finset.card_le_card (settled_clean S d actual canonical u)
  change (exceptional S next canonical u) = _ at he
  change _ ≤ (settled S next canonical u).card at hs
  by_cases hd : d u
  · rw [ite_eq_left hd] at he
    rw [he,Finset.card_empty] at h
    omega
  · rw [ite_eq_right hd] at he
    rw [he] at h
    have hn : (exceptional S actual canonical u).card ≤ (settled S actual canonical u).card :=
      le_of_not_gt hd
    omega

theorem clean_work (S : Finset Point) (actual canonical : Owners ν) (u : ν)
    (hd : Dirty S actual canonical u) :
    (occupants S actual u).card ≤ 2*(exceptional S actual canonical u).card := by
  have hp := partition_card S actual canonical u
  unfold Dirty at hd
  omega

end DCH.IntervalTree
