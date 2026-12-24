module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedExit
public import DCH.Unified.Merger.TwoPhaseEngine.RaySigns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Filter ColumnRay
open TieBookWrapper (Heap)
open scoped Classical

structure ClippedSigns (f : Heap) (x : Data) (sd : Bool) (τ : Params) : Prop where
  orient : ∀ d, Refine.Ends f d → ∀ w ∈ x.lane sd,
    Perturb.HasSign (decidePred polyOrient ![d.a.point, d.b.point, w.point])
      (orientReal (d.a.eval τ) (d.b.eval τ) (w.eval τ))
  side : ∀ d, Refine.Ends f d → ∀ u ∈ x.lane sd, ∀ v ∈ x.lane sd, ∀ k ∈ x.cuts sd,
    let args := ![d.a.point, d.b.point, u.point, v.point, k.left.point, k.right.point]
    Perturb.HasSign (decidePred polySideOfMeet args) (evalPoly polySideOfMeet fun i => (args i).eval τ)
  meetX : ∀ p, Access.Cache f p → ∀ u ∈ x.lane sd, ∀ v ∈ x.lane sd, ∀ k ∈ x.cuts sd,
    let args := ![u.point, v.point, k.left.point, k.right.point, p.point]
    Perturb.HasSign (decidePred polyMeetXVsPt args) (evalPoly polyMeetXVsPt fun i => (args i).eval τ)

theorem clipped_signs (f : Heap) (x : Data) (sd : Bool) :
    ∀ᶠ τ in levels, ClippedSigns f x sd τ := by
  have hmem {w : Loc} (m : Access.Cache f w) : w.cache ∈ f.keys := by
    obtain ⟨_, rd, _⟩ := m; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  have h1 : ∀ᶠ τ in levels, ∀ d, Refine.Ends f d → ∀ w ∈ x.lane sd,
      Perturb.HasSign (decidePred polyOrient ![d.a.point, d.b.point, w.point])
        (orientReal (d.a.eval τ) (d.b.eval τ) (w.eval τ)) := by
    filter_upwards [frame_signs f x sd] with τ fs d ends w mw
    exact fs d ends w (List.mem_map_of_mem mw)
  have h2 : ∀ᶠ τ in levels, ∀ i j : ↥f.keys, ∀ d, Refine.Ends f d → d.a.cache = i.val → d.b.cache = j.val →
      ∀ u ∈ x.lane sd, ∀ v ∈ x.lane sd, ∀ k ∈ x.cuts sd,
        let args := ![d.a.point, d.b.point, u.point, v.point, k.left.point, k.right.point]
        Perturb.HasSign (decidePred polySideOfMeet args) (evalPoly polySideOfMeet fun m => (args m).eval τ) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ex : ∃ d : Line, Refine.Ends f d ∧ d.a.cache = i.val ∧ d.b.cache = j.val
    · obtain ⟨d, ends, li, rj⟩ := ex
      have ok : ∀ᶠ τ in levels, ∀ u ∈ x.lane sd, ∀ v ∈ x.lane sd, ∀ k ∈ x.cuts sd,
          let args := ![d.a.point, d.b.point, u.point, v.point, k.left.point, k.right.point]
          Perturb.HasSign (decidePred polySideOfMeet args) (evalPoly polySideOfMeet fun m => (args m).eval τ) :=
        (eventually_all_finite (x.lane sd).finite_toSet).mpr fun u _ =>
        (eventually_all_finite (x.lane sd).finite_toSet).mpr fun v _ =>
        (eventually_all_finite (x.cuts sd).finite_toSet).mpr fun k _ =>
          decidePred_sound polySideOfMeet ![d.a.point, d.b.point, u.point, v.point, k.left.point, k.right.point]
      filter_upwards [ok] with τ h e ep el er u mu v mv k mk
      have ea := Scan.cache_eq (Refine.cache_tag ends.1) (v := e.a.point) (by rw [li, ← el]; exact Refine.cache_tag ep.1)
      have eb := Scan.cache_eq (Refine.cache_tag ends.2) (v := e.b.point) (by rw [rj, ← er]; exact Refine.cache_tag ep.2)
      simpa only [ea, eb] using h u mu v mv k mk
    · exact Eventually.of_forall fun _ d ends li rj => (ex ⟨d, ends, li, rj⟩).elim
  have h3 : ∀ᶠ τ in levels, ∀ i : ↥f.keys, ∀ p, Access.Cache f p → p.cache = i.val →
      ∀ u ∈ x.lane sd, ∀ v ∈ x.lane sd, ∀ k ∈ x.cuts sd,
        let args := ![u.point, v.point, k.left.point, k.right.point, p.point]
        Perturb.HasSign (decidePred polyMeetXVsPt args) (evalPoly polyMeetXVsPt fun m => (args m).eval τ) := by
    refine eventually_all.mpr fun i => ?_
    by_cases ex : ∃ p : Loc, Access.Cache f p ∧ p.cache = i.val
    · obtain ⟨p, cp, pi⟩ := ex
      have ok : ∀ᶠ τ in levels, ∀ u ∈ x.lane sd, ∀ v ∈ x.lane sd, ∀ k ∈ x.cuts sd,
          let args := ![u.point, v.point, k.left.point, k.right.point, p.point]
          Perturb.HasSign (decidePred polyMeetXVsPt args) (evalPoly polyMeetXVsPt fun m => (args m).eval τ) :=
        (eventually_all_finite (x.lane sd).finite_toSet).mpr fun u _ =>
        (eventually_all_finite (x.lane sd).finite_toSet).mpr fun v _ =>
        (eventually_all_finite (x.cuts sd).finite_toSet).mpr fun k _ =>
          decidePred_sound polyMeetXVsPt ![u.point, v.point, k.left.point, k.right.point, p.point]
      filter_upwards [ok] with τ h q cq qi u mu v mv k mk
      have ep := Scan.cache_eq (Refine.cache_tag cp) (v := q.point) (by rw [pi, ← qi]; exact Refine.cache_tag cq)
      simpa only [ep] using h u mu v mv k mk
    · exact Eventually.of_forall fun _ p cp pi => (ex ⟨p, cp, pi⟩).elim
  filter_upwards [h1, h2, h3] with τ a b c
  exact ⟨a, fun d ends => b ⟨_, hmem ends.1⟩ ⟨_, hmem ends.2⟩ d ends rfl rfl,
    fun p cp => c ⟨_, hmem cp⟩ p cp rfl⟩

theorem orient_le_iff {a b p : Point} (hab : a.1 < b.1) :
    orientReal a b p ≤ 0 ↔ p.2 ≤ lineYAt a b p.1 := by
  have dx : 0 < b.1 - a.1 := sub_pos.mpr hab
  have eq : orientReal a b p = (b.1 - a.1) * (p.2 - lineYAt a b p.1) := by
    simp only [orientReal, lineYAt]; field_simp [dx.ne']; ring
  rw [eq]; constructor <;> intro h <;> nlinarith

theorem ClippedSigns.orient_iff {f : Heap} {x : Data} {sd : Bool} {τ : Params}
    (sg : ClippedSigns f x sd τ) {d : Line} (ends : Refine.Ends f d)
    (hab : (d.a.eval τ).1 < (d.b.eval τ).1) {w : Loc} (mw : w ∈ x.lane sd) :
    Shadow.accepts true (decidePred polyOrient ![d.a.point, d.b.point, w.point]) = true ↔
      (w.eval τ).2 ≤ lineYAt (d.a.eval τ) (d.b.eval τ) (w.eval τ).1 := by
  rw [accepts_sign (sg.orient d ends w mw) true]; simpa using orient_le_iff hab

theorem ClippedSigns.side_iff {f : Heap} {x : Data} {sd : Bool} {τ : Params}
    (sg : ClippedSigns f x sd τ) {d : Line} (ends : Refine.Ends f d)
    (hab : (d.a.eval τ).1 < (d.b.eval τ).1) {u v : Loc} (mu : u ∈ x.lane sd) (mv : v ∈ x.lane sd)
    {k : Cut} (mk : k ∈ x.cuts sd)
    (nz : (homMeet (u.eval τ) (v.eval τ) (k.left.eval τ) (k.right.eval τ)).2.2 ≠ 0) :
    let m := homMeet (u.eval τ) (v.eval τ) (k.left.eval τ) (k.right.eval τ)
    let P : Point := (m.1 / m.2.2, m.2.1 / m.2.2)
    Shadow.accepts true (decidePred polySideOfMeet ![d.a.point, d.b.point, u.point, v.point, k.left.point, k.right.point]) = true ↔
      P.2 ≤ lineYAt (d.a.eval τ) (d.b.eval τ) P.1 := by
  have h := sg.side d ends u mu v mv k mk; dsimp only at h
  rw [eval_polySideOfMeet (fun i => (![d.a.point, d.b.point, u.point, v.point, k.left.point, k.right.point] i).eval τ) nz] at h
  rw [accepts_scaled h nz true]; simpa [Loc.eval] using orient_le_iff hab

theorem ClippedSigns.meetX_iff {f : Heap} {x : Data} {sd : Bool} {τ : Params}
    (sg : ClippedSigns f x sd τ) {p : Loc} (cp : Access.Cache f p)
    {u v : Loc} (mu : u ∈ x.lane sd) (mv : v ∈ x.lane sd) {k : Cut} (mk : k ∈ x.cuts sd)
    (nz : (homMeet (u.eval τ) (v.eval τ) (k.left.eval τ) (k.right.eval τ)).2.2 ≠ 0) (back : Bool) :
    let m := homMeet (u.eval τ) (v.eval τ) (k.left.eval τ) (k.right.eval τ)
    Shadow.accepts back (decidePred polyMeetXVsPt ![u.point, v.point, k.left.point, k.right.point, p.point]) = true ↔
      if back then m.1 / m.2.2 ≤ (p.eval τ).1 else (p.eval τ).1 ≤ m.1 / m.2.2 := by
  have h := sg.meetX p cp u mu v mv k mk; dsimp only at h
  rw [eval_polyMeetXVsPt (fun i => (![u.point, v.point, k.left.point, k.right.point, p.point] i).eval τ) nz] at h
  rw [accepts_scaled h nz back]; cases back <;> simp [sub_nonneg, Loc.eval]

end DCH.Unified.Merger.TwoPhaseEngine.Wing
