module

public import DCH.Merger.InitialAssemble
public import DCH.Merger.BandCollection
import Mathlib.Tactic

/-! Selections in a streak are exactly the rows grouped at creation.
Name each marker by its actual saved cell or by the equality index. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Seeding
open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

variable {ps : List (HeldSegment T G table)} {qs : List (HeldSegment S K other)}
  {i : EdgeEquality S T G} {j : EdgeEquality T S K}

open OracleArray TreeSplitter
variable {cs : List (PointCertificate S T G)} {arr last : ColumnArray (UpperChain S)}
  {work energy : ℕ} {s : Sites table (.equality e) (.equality f)}

private theorem ends {p q : P} (r : HeldSites table p q) :
    ∀v∈stored r,v.hi∈r.ends := by
  induction r with
  | done => simp [stored]
  | step c tail ih =>
    intro v m
    apply Finset.mem_insert_of_mem
    rcases List.mem_cons.mp m with rfl|later
    · exact tail.first_end
    · exact ih _ later

theorem Load.recorded (run : Load table cs arr ps last work energy) :
    ∀b∈ps,∀c∈cs.filter (certIn (columns b)),c∈names (stored b.cells) := by
  induction run with
  | done => simp
  | @step _ _ _ _ _ _ _ _ _ _ r keys _ _ keep _ ih =>
    intro v m c mc
    rcases List.mem_cons.mp m with rfl|later
    · have col : c.origin.1∈(stored r).map (fun z => z.hi.point.1) := by
        rw [keep.cuts,keys]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,mc,rfl⟩)
      obtain ⟨z,mz,zx⟩ := List.mem_map.mp col
      have same : z.hi=.selected c :=
        SiteEnd.column_injective (a₁:=z.hi) (a₂:=.selected c) zx
      have at_ : SiteEnd.selected c∈r.ends := same ▸ ends r _ mz
      have marked := names_stored r
      simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty] at marked
      change c∈names (stored r)
      rw [marked]
      exact Finset.mem_biUnion.mpr ⟨_,at_,by simp⟩
    · exact ih _ later _ mc

theorem Load.marked (run : Load table cs arr ps last work energy) (saved : inside s=records ps)
    (mem : (l,h)∈ps.map columns) {v : Selected}
    (mv : v∈(cs.map Selected.ofCertificate).filter (inBand (l,h))) :
    ∃ c∈s.certs,Selected.ofCertificate c=v := by
  obtain ⟨b,mb,eq⟩ := List.mem_map.mp mem
  obtain ⟨ms,in_⟩ := List.mem_filter.mp mv
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp ms
  have hit := run.recorded b mb c (List.mem_filter.mpr ⟨mc,by rw [eq]; exact in_⟩)
  refine ⟨c,?_,rfl⟩
  rw [←names_inside,saved]
  apply Finset.mem_union_left
  simp only [names,List.mem_toFinset,List.mem_flatMap,records] at hit ⊢
  obtain ⟨v,mv,m⟩ := hit
  exact ⟨v,⟨b,mb,mv⟩,m⟩

theorem markers (run : Load table cs arr ps last work energy) (saved : inside s=records ps)
    (w : Strip e f x y) {a b : Gate} (ma : a∈gateList S T) (mb : b∈gateList S T)
    (range : ∀g∈gateList S T,g.point.1∈Icc e.point.1 f.point.1)
    (mem : (a.point.1,b.point.1)∈ps.map columns) :
    streakMarkers a.point b.point ((cs.map Selected.ofCertificate).filter (inBand (a.point.1,b.point.1))) ⊆
      fields s.certs s.equalities := by
  intro q m
  simp only [streakMarkers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_map] at m
  rcases m with ((rfl|rfl)|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩
  · exact w.index s (range _ ma) (Exterior.gate_contact ma)
  · exact w.index s (range _ mb) (Exterior.gate_contact mb)
  · obtain ⟨c,mc,rfl⟩ := run.marked saved mem hv
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,mc,rfl⟩))
  · obtain ⟨c,mc,rfl⟩ := run.marked saved mem hv
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,mc,rfl⟩))

end Seeding

end DCH.Merger
