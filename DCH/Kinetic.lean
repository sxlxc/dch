module

public import DCH.Envelope
public import DCH.Blocks
import Mathlib.Tactic

/-! Correctness of the kinetic secondary set and the expiration-event filter
in §3.5. Advancing over many events of one block causes only one fresh
block lookup at the requested time. -/

@[expose] public section
noncomputable section
namespace DCH.Kinetic
open Envelope

/-- The block representative remains a minimizer until its first finite
expiration, and at that endpoint it ties the next active segment. -/
structure AnswerAt (B : Finset Point) (t : ℝ) where
  line : Point
  stored : line ∈ B
  active : t ∈ activity B line
  expires : WithTop ℝ
  future : ∀ u, t ≤ u → (u ∈ activity B line ↔ ↑u ≤ expires)

/-- Infinity is used only when the answer remains active for all later times. -/
def AnswerAt.advance {t u : ℝ} (htu : t ≤ u) (x : AnswerAt B t)
    (get : Unit → AnswerAt B u) : AnswerAt B u × ℕ :=
  if h : ↑u < x.expires then
    (⟨x.line,x.stored,(x.future u htu).mpr h.le,x.expires, fun v hv => x.future v (htu.trans hv)⟩,0)
  else (get (),1)

theorem advance_count {t u : ℝ} (htu : t ≤ u) (x : AnswerAt B t) (get : Unit → AnswerAt B u) :
    (x.advance htu get).2 = if x.expires ≤ ↑u then 1 else 0 := by
  unfold AnswerAt.advance
  split <;> rename_i h
  · simp [h.not_ge]
  · simp [le_of_not_gt h]

/-- Lazy entries can stay in the secondary heap so long as they are live.
There must be one attaining line from every nonempty block in the heap. -/
theorem secondary_correct (groups : Finset (Finset Point)) (live secondary : Finset Point) (t : ℝ)
    (partition : live = groups.biUnion id) (valid : secondary ⊆ live)
    (represented : ∀ B ∈ groups, B.Nonempty → ∃ a ∈ secondary, a ∈ B ∧ t ∈ activity B a)
    {ans : Point} (ha : ans ∈ secondary) (hm : t ∈ activity secondary ans) :
    ans ∈ live ∧ t ∈ activity live ans := by
  refine ⟨valid ha, ?_⟩
  intro b hb
  obtain ⟨B,hB,hb'⟩ := Finset.mem_biUnion.mp (partition ▸ hb)
  obtain ⟨a,hs,_,hactive⟩ := represented B hB ⟨b,hb'⟩
  exact (hm a hs).trans (hactive b hb')

/-- A genuine expiration changes the right-active answer even when queried
at the event itself. This strict progress is what prevents retriggering it
on repeated calls with identical time. -/
structure RightAnswer (B : Finset Point) (t : ℝ) extends AnswerAt B t where
  later : ↑t < expires

theorem rightAnswer_exists (B : Finset Point) (hn : B.Nonempty) (t : ℝ) :
    Nonempty (RightAnswer B t) := by
  classical
  let A := B.filter (fun a => t ∈ activity B a)
  have hA : A.Nonempty := by
    obtain ⟨p,hp,he⟩ := envelope_attained B hn t
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,(active_iff_eq hp t).mpr he⟩⟩
  obtain ⟨p,hp,hmin⟩ := A.exists_min_image Prod.fst hA
  obtain ⟨hpB,hpt⟩ := Finset.mem_filter.mp hp
  have grow : ∀ a ∈ B, ∃ v > t, dual p v ≤ dual a v := by
    intro a ha
    rcases lt_or_eq_of_le (hpt a ha) with hs | hEq
    · have hopen : IsOpen {v | dual p v < dual a v} := isOpen_lt (by unfold dual; fun_prop) (by unfold dual; fun_prop)
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hs)
      refine ⟨t+ε/2,by linarith,le_of_lt (hball ?_)⟩
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by linarith : 0 < ε/2)]
      linarith
    · have hsa := hmin a (Finset.mem_filter.mpr ⟨ha,fun b hb => hEq ▸ hpt b hb⟩)
      refine ⟨t+1,by linarith,?_⟩
      dsimp [dual] at hEq hsa ⊢
      linarith
  choose v hv hle using grow
  let ends := B.attach.image (fun a : B => v a.val a.property)
  have hE : ends.Nonempty := Finset.Nonempty.image (by simpa using hn) _
  let z := ends.min' hE
  have hzt : t < z := (Finset.lt_min'_iff ..).mpr (by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact hv a a.2)
  have hz : z ∈ activity B p := by
    intro a ha
    have hzv : z ≤ v a ha := ends.min'_le _ (Finset.mem_image.mpr ⟨⟨a,ha⟩,by simp,rfl⟩)
    have h₀ : t ∈ activity {a} p := fun b hb => (Finset.mem_singleton.mp hb) ▸ hpt a ha
    have h₁ : v a ha ∈ activity {a} p := fun b hb => (Finset.mem_singleton.mp hb) ▸ hle a ha
    exact activity_between h₀ h₁ hzt.le hzv a (Finset.mem_singleton_self a)
  by_cases hbounded : BddAbove (activity B p)
  · let y := sSup (activity B p)
    have hmax := (activity_closed B p).isGreatest_csSup (show (activity B p).Nonempty from ⟨t,hpt⟩) hbounded
    refine ⟨⟨⟨p,hpB,hpt,↑y,?_⟩,WithTop.coe_lt_coe.mpr (hzt.trans_le (hmax.2 hz))⟩⟩
    intro u htu
    rw [WithTop.coe_le_coe]
    exact ⟨fun h => hmax.2 h, fun huy => activity_between hpt hmax.1 htu huy⟩
  · refine ⟨⟨⟨p,hpB,hpt,⊤,?_⟩,WithTop.coe_lt_top _⟩⟩
    intro u htu
    simp only [le_top,iff_true]
    obtain ⟨v,hv,huv⟩ := not_bddAbove_iff.mp hbounded u
    exact activity_between hpt hv htu huv.le

end DCH.Kinetic
