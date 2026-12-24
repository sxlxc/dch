module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateIncidenceWrites
import Mathlib.Tactic

/-! Apply the actual sparse Apply Shortcuts write list to the cutting incidences. Duplicate writes by the same anchor do not require a dictionary or a deduplication pass. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

open ApplyShortcuts (facePoint extent_end Predecessor)
variable {old : List CutGuard} {g h : CutGuard} {p q : Point}
  {edge : Point → Option CutGuard} {buf : Reestablish.Buffer} {x : ℝ}

open SpliceView ShortcutExtentRepair
variable {v : SpliceView} {owners : AnchorOwners v} {get : Shortcut → CutGuard}

def previous (jobs : List Write) (get : Shortcut → CutGuard) := jobs.map (fun j => get j.key)
def nextRows (jobs : List Write) := jobs.filterMap Write.value

theorem after_write (v : SpliceView) (drop : Option Shortcut) (get : Shortcut → CutGuard)
    (keys : List Shortcut) (g : CutGuard) :
    after (keys.map (emit v drop get)) g =
      if g.cut∈keys then (emit v drop get g.cut).value else some g := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    by_cases same : k=g.cut
    · subst k;simp [after,emit]
    · simpa [after,emit,same,Ne.symm same] using ih

theorem apply_change (index : Extents T H old) (handles : Addressed old get)
    (stored : owners.Correct H) :
    let jobs := writes owners get
    Change old (previous jobs get) (nextRows jobs) (old.filterMap (after jobs)) := by
  let jobs := writes owners get
  let change := emit v owners.retire get
  have live (k) (m : k∈owners.candidates) : get k∈old ∧ (get k).cut=k := by
    obtain ⟨g,mg,rfl⟩ := (index.members k).mp (owners.sound stored m)
    rw [handles _ mg]
    exact ⟨mg,rfl⟩
  have prev (g) : g∈previous jobs get ↔ ∃k∈owners.candidates,get k=g := by
    simp only [previous,jobs,writes,List.map_map,List.mem_map,Function.comp_def,emit]
  have fresh (g) : g∈nextRows jobs ↔ ∃k∈owners.candidates,(change k).value=some g := by
    simp only [nextRows,jobs,writes,List.mem_filterMap,List.mem_map,change]
    grind
  have eq (g) : after jobs g=if g.cut∈owners.candidates then (change g.cut).value else some g :=
    after_write ..
  have at_ {g} (m : g∈old) : g∈previous jobs get ↔ g.cut∈owners.candidates := by
    rw [prev]
    constructor
    · rintro ⟨k,km,rfl⟩
      rwa [(live _ km).2]
    · exact fun h => ⟨g.cut,h,handles _ m⟩
  constructor
  · intro g gm
    obtain ⟨k,m,rfl⟩ := (prev g).mp gm
    exact (live _ m).1
  · intro g
    rw [List.mem_filterMap,fresh]
    constructor
    · rintro ⟨u,mu,found⟩
      rw [eq] at found
      split at found
      · rename_i h
        exact .inl ⟨_,h,found⟩
      · rename_i h
        cases found
        exact .inr ⟨mu,mt (at_ mu).mp h⟩
    · rintro (⟨k,km,h⟩|⟨m,missing⟩)
      · have now := live _ km
        exact ⟨get k,now.1,by rw [eq,now.2,ite_eq_left km,h]⟩
      · exact ⟨g,m,by rw [eq,ite_eq_right (mt (at_ m).mpr missing)]⟩

def refreshLinks (edge : Fields) (get : Shortcut → CutGuard) (jobs : List Write) : TimeM ℕ Fields := do
  TimeM.tick (7*jobs.length+1)
  patchLinks edge (previous jobs get) (nextRows jobs)

theorem refresh_correct (index : Extents T H old) (handles : Addressed old get)
    (stored : owners.Correct H) (inc : Incidences old edge)
    (order : Ordered (old.filterMap (after (writes owners get)))) :
    let jobs := writes owners get
    let out := refreshLinks edge get jobs
    Incidences (old.filterMap (after jobs)) out.ret ∧ out.time≤102 := by
  let jobs := writes owners get
  have fit := apply_change index handles stored
  obtain ⟨result,time⟩ := fit.update index.order order inc
  have count : jobs.length≤3 := by simpa [jobs,writes] using owners.candidates_length
  have n : (previous jobs get).length=jobs.length := List.length_map ..
  have m : (nextRows jobs).length≤jobs.length := List.length_filterMap_le ..
  simp only [refreshLinks,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick]
  refine ⟨result,?_⟩
  change 7*jobs.length+1+(patchLinks edge (previous jobs get) (nextRows jobs)).time≤_
  rw [time]
  unfold jobs at n m count ⊢
  omega

end CreateShortcuts

end DCH.Merger
