module

public import DCH.KLevel.Event

/-! Two ordinary right-contact queries produce the first crossing. The lower
group is reflected so that the same lower-envelope interface handles it. -/

@[expose] public section

noncomputable section

namespace DCH.KLevel

open IntervalTree Parametric

def mirror (a : Point) : Point := (-a.1,-a.2)
@[simp] theorem mirror_mirror (a : Point) : mirror (mirror a) = a := by simp [mirror]

theorem reflected_bound (a b : Point) : lineBound (mirror a) (mirror b) = endTime a b := by
  unfold lineBound endTime
  simp only [mirror,neg_lt_neg_iff]
  split <;> rename_i h
  · simp [Parametric.lineBound,h,edgeSlope]; ring
  · simp [Parametric.lineBound,h]

theorem reflected_group (L : Finset Point) (p : Point) :
    rightBound (L.image mirror) (mirror p) = L.inf (fun a => endTime a p) := by
  simp [rightBound,Finset.inf_image,Function.comp_def,reflected_bound]

/-- A returned contact carries its line handle. These certificates are
provided by the dynamic right-contact query on a feasible query line. -/
structure Contacts {S rank} (s : Partition S rank) where
  lower : Option Point
  upper : Option Point
  lower_ok : BoundAnswer (s.low.image mirror) (mirror s.mid) lower
  upper_ok : BoundAnswer s.high s.mid upper

theorem contacts_exist {S rank} (s : Partition S rank) : Nonempty (Contacts s) := by
  obtain ⟨l,hl⟩ := boundAnswer_exists (s.low.image mirror) (mirror s.mid)
  obtain ⟨u,hu⟩ := boundAnswer_exists s.high s.mid
  exact ⟨⟨l,u,hl,hu⟩⟩

inductive Event {S rank} (s : Partition S rank) where
  | last (h : s.expires = ⊤)
  | cross (t : ℝ) (h : s.expires = ↑t) (hit : s.Hit t)

/-- Compare the two returned times. Infinite times need no handle. -/
def chooseEvent {S rank} (s : Partition S rank) (c : Contacts s) : Event s := by
  have he : s.expires = min (value (mirror s.mid) c.lower) (value s.mid c.upper) := by
    rw [c.lower_ok.1,c.upper_ok.1,reflected_group]
    rfl
  by_cases hlo : value (mirror s.mid) c.lower ≤ value s.mid c.upper
  · rw [min_eq_left hlo] at he
    cases hl : c.lower with
    | none => exact .last (by simpa [hl,value] using he)
    | some p =>
      obtain ⟨hp,hlt⟩ := c.lower_ok.2 p hl
      have hor : mirror p ∈ s.low := by
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
        simpa using ha
      let t := edgeSlope p (mirror s.mid)
      have hval : value (mirror s.mid) c.lower = ↑t := by simp [t,hl,value,lineBound,hlt]
      have hend : endTime (mirror p) s.mid = ↑t := by
        rw [←reflected_bound,mirror_mirror]
        simpa [hl,value] using hval
      exact .cross t (he.trans hval) (.below _ hor hend)
  · rw [min_eq_right (le_of_not_ge hlo)] at he
    cases hu : c.upper with
    | none => exact .last (by simpa [hu,value] using he)
    | some p =>
      obtain ⟨hp,hlt⟩ := c.upper_ok.2 p hu
      let t := edgeSlope p s.mid
      have hval : value s.mid c.upper = ↑t := by simp [t,hu,value,lineBound,hlt]
      exact .cross t (he.trans hval) (.above p hp (by simpa [endTime,hu,value] using hval))

end DCH.KLevel
