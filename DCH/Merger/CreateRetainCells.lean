module

public import DCH.Merger.CreateRetainSite
import Mathlib.Tactic

/-! Cast each saved splitter and both polarities of the tiling to a renewed shortcut family. The data of the splitters stay in place. -/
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

variable (mp : p.marks⊆E) (mq : q.marks⊆E)

def cell (c : Cell tab p q) : Cell tab (keep.site p mp) (keep.site q mq) := by
  cases c with
  | forward p q a sound width =>
    let f := keep.saved mp mq a
    have gap := SiteEnd.covered_gap _ _ f.valid.2.1 (f.valid.1.search_covered f.valid.2.2.1 f.valid.2.2.2)
    refine .forward _ _ f ⟨gap,?_⟩ (by simpa only [keep.point] using width)
    intro x pos
    simp only [keep.point] at pos
    exact (keep.zone (span_between (inner p) (inner q) pos)
      (span_between (endpoint_mem p) (endpoint_mem q) pos)).mpr (sound.2 x pos)
  | reverse e f width sign =>
    refine .reverse (keep.equality e) (keep.equality f) width ?_
    intro x pos
    apply lt_of_not_ge
    have earlier := keep.zone (span_between e.inner f.inner (Ioo_subset_Icc_self pos))
      (span_between (endpoint_mem (.equality e)) (endpoint_mem (.equality f)) (Ioo_subset_Icc_self pos))
    exact fun h => (sign x pos).not_ge (earlier.mp h)

theorem cell_energy (c : Cell tab p q) : (keep.cell mp mq c).energy=c.energy := by
  cases c with
  | forward p q a => exact keep.saved_energy mp mq a
  | reverse => rfl

theorem cell_keys (c : Cell tab p q) : (keep.cell mp mq c).crossingKeys=c.crossingKeys := by
  cases c <;> rfl

theorem head (s : Sites tab p q) (h : s.markerSet⊆E) : p.marks⊆E :=
  fun _ m => h (Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr List.mem_cons_self,m⟩)

theorem last (s : Sites tab p q) (h : s.markerSet⊆E) : q.marks⊆E :=
  fun _ m => h (Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr s.last_record,m⟩)

theorem more {c : Cell tab p q} {rest : Sites tab q r} (h : (Sites.step c rest).markerSet⊆E) :
    rest.markerSet⊆E := by
  intro z m
  obtain ⟨u,mu,hz⟩ := Finset.mem_biUnion.mp m
  exact h (Finset.mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr
    (List.mem_cons_of_mem _ (List.mem_toFinset.mp mu)),hz⟩)

def sites : {p q : Endpoint} → (s : Sites tab p q) → (h : s.markerSet⊆E) →
    Sites tab (keep.site p (head s h)) (keep.site q (last s h))
  | _,_,.done _,_ => .done _
  | _,_,.step c tail,h => .step (keep.cell (head _ h) (head tail (more h)) c)
      (sites tail (more h))

variable (s : Sites tab p q) (h : s.markerSet⊆E)

theorem energy : (keep.sites s h).energy=s.energy := by
  induction s with
  | done => rfl
  | step c tail ih => exact congrArg₂ Nat.add (keep.cell_energy _ _ _) (ih (more h))

theorem keys : (keep.sites s h).rowKeys=s.rowKeys := by
  induction s with
  | done => rfl
  | step c tail ih =>
    simp only [sites,Sites.rowKeys,keep.key,keep.cell_keys,ih]

theorem records : (keep.sites s h).records.map ownerKey=s.records.map ownerKey := by
  induction s with
  | done => rfl
  | step c tail ih => simp only [sites,Sites.records,List.map_cons,keep.key,ih]

theorem origins : (keep.sites s h).selected=s.selected := by
  induction s with
  | done => exact keep.selection _
  | step c tail ih => exact congrArg₂ (·∪·) (keep.selection _) (ih (more h))

theorem all_marks : (keep.sites s h).markerSet=s.markerSet := by
  have one {G : Finset Shortcut} {p q r : SiteEnd S T G} (c : Cell tab p q) (tail : Sites tab q r) :
      (Sites.step c tail).markerSet=p.marks∪tail.markerSet := by
    simp [Sites.markerSet,endMarks,Sites.records,Finset.biUnion_insert]
  induction s with
  | done => simp [sites,Sites.markerSet,endMarks,Sites.records,keep.markers]
  | step c tail ih =>
    simp only [sites,one,keep.markers,ih]

end Historical.Preserves

end DCH.Merger
