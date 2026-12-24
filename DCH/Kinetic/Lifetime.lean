module

public import DCH.Kinetic.Secondary

/-! Changes of the right-active answer in a deletion-only block lifetime.
Endpoints can be queried repeatedly and several lines may tie there. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Envelope

def RightActive (B : Finset Point) (p : Point) (t : ℝ) : Prop :=
  t ∈ activity B p ∧ ∃ u > t, u ∈ activity B p

theorem RightAnswer.rightActive {B t} (a : RightAnswer B t) : RightActive B a.line t := by
  refine ⟨a.active,?_⟩
  cases h : a.expires with
  | top =>
    refine ⟨t+1,by linarith,(a.future _ (by linarith)).mpr (by simp [h])⟩
  | coe e =>
    have ht := a.later
    rw [h,WithTop.coe_lt_coe] at ht
    exact ⟨e,ht,(a.future _ ht.le).mpr h.ge⟩

theorem RightActive.unique {B p q t} (hp : p ∈ B) (hq : q ∈ B) (ha : RightActive B p t)
    (hb : RightActive B q t) : p = q := by
  obtain ⟨ht,u,hu,hu'⟩ := ha
  obtain ⟨hs,v,hv,hv'⟩ := hb
  let z := min u v
  have htz : t < z := lt_min hu hv
  have hz₁ := activity_between ht hu' htz.le (min_le_left u v)
  have hz₂ := activity_between hs hv' htz.le (min_le_right u v)
  have he := (ht _ hq).antisymm (hs _ hp)
  have he' := (hz₁ _ hq).antisymm (hz₂ _ hp)
  have hx : p.1 = q.1 := by
    dsimp [dual] at he he'
    apply (mul_left_inj' (sub_ne_zero.mpr htz.ne')).mp
    nlinarith
  apply Prod.ext hx
  dsimp [dual] at he
  rw [hx] at he
  linarith

/-- A newly chosen right-active line cannot have been right-active on any
earlier block snapshot. This argument includes an update exactly at a tie. -/
theorem changed_ne_previous {A B : Finset Point} (hs : B ⊆ A) {a p q : Point} {u t v : ℝ}
    (ht : u ≤ t) (hv : t ≤ v) (ha : RightActive A a u) (hp : RightActive B p t)
    (hq : RightActive B q v) (pm : p ∈ B) (qm : q ∈ B) (hne : p ≠ q) : a ≠ q := by
  rintro rfl
  obtain ⟨_,w,hw,hact⟩ := hq
  have hu := activity_antitone hs a ha.1
  have htw := hv.trans_lt hw
  exact hne (hp.unique pm qm ⟨activity_between hu hact ht htw.le,w,htw,hact⟩)

/-- Each record is a genuine answer change due to a forward scan. Lines
installed directly by an external deletion are accounted for by that deletion. -/
structure Change where
  block : Finset Point
  start : ℝ
  finish : ℝ
  fromLine : Point
  newLine : Point
  forward : start ≤ finish
  from_mem : fromLine ∈ block
  new_mem : newLine ∈ block
  from_active : RightActive block fromLine start
  new_active : RightActive block newLine finish
  changed : fromLine ≠ newLine

theorem change_count {ι : Type} [LinearOrder ι] [Fintype ι] (initial : Finset Point) (ev : ι → Change)
    (first : ∀ i, (ev i).block ⊆ initial) (shrink : ∀ i j, i < j → (ev j).block ⊆ (ev i).block)
    (order : ∀ i j, i < j → (ev i).finish ≤ (ev j).start) : Fintype.card ι ≤ initial.card := by
  let line (i : ι) : initial := ⟨(ev i).newLine,first i (ev i).new_mem⟩
  have hlt {i j : ι} (h : i < j) : (ev i).newLine ≠ (ev j).newLine :=
    changed_ne_previous (shrink i j h) (order i j h) (ev j).forward (ev i).new_active
      (ev j).from_active (ev j).new_active (ev j).from_mem (ev j).new_mem (ev j).changed
  apply le_trans (Fintype.card_le_of_injective line ?_) (by simp)
  intro i j hh
  have he : (ev i).newLine = (ev j).newLine := congrArg Subtype.val hh
  exact le_antisymm (le_of_not_gt (fun h => hlt h he.symm)) (le_of_not_gt (fun h => hlt h he))

end DCH.Kinetic
