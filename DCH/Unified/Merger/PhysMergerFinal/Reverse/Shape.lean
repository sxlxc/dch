module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Load
public import DCH.Unified.Merger.TwoPhaseEngine.FrontMaintenance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open FingerTree24Mut (Step)
open Second.Direction (Keeps bit)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData} {pins : List ℕ}


open Second Refine Historical
variable {raw : List (SiteBand S T H)} {ys : List SiteData} {b : Bool} {size : ℕ}

def Shape (raw : List (SiteBand S T H)) (blocks : List (HeldSegment S D tab)) :=
  blocks.map Seeding.columns = (interiorBands raw).filterMap reverseColumns

theorem Stack.shape {mode rel}
    (stack : Stack mode base rel h w raw.reverse zs blocks.reverse pins) :
    Shape raw blocks := by
  simpa only [Shape,List.reverse_reverse] using stack.models.2

theorem Shape.widths (d : Repaired raw)
    (shape : Shape raw blocks) :
    ∀ block ∈ blocks, block.a.point.1 < block.b.point.1 := by
  intro block m
  have cols := shape
  unfold Shape at cols
  have pos := List.mem_map_of_mem (f:=Seeding.columns) m
  rw [cols] at pos
  obtain ⟨band,mem,eq⟩ := List.mem_filterMap.mp pos
  have lt := (d.complete.1.restrictions _ (List.mem_filter.mp mem).1).2.2.1
  cases band with
  | ordinary => cases eq
  | reversed p q =>
    cases p with
    | cut => cases eq
    | equality e =>
    cases q with
    | cut => cases eq
    | equality a =>
      obtain ⟨lo,hi⟩ := Prod.mk.inj (show (e.point.1,a.point.1) = (block.a.point.1,block.b.point.1)
        from Option.some.inj eq)
      rw [←lo,←hi];exact lt

private theorem locate (models : blocks.Forall₂ (CandidateModels b τ) ys)
    (j : Refine.Job T S D) (hit : j ∈ jobs blocks ys) :
    j.columns ∈ blocks.map Seeding.columns := by
  rw [jobs,List.mem_reverse] at hit
  induction models with
  | nil => cases hit
  | cons h _ ih =>
    rw [List.zipWith_cons_cons] at hit
    rw [List.map_cons]
    rcases List.mem_cons.mp hit with rfl|m
    · exact List.mem_cons_self
    exact .tail _ (ih m)

theorem Shape.positive
    (d : Repaired raw) (cuts : ∀ k ∈ D, k.Local (upperClosure T) (upperClosure S))
    (shape : Shape raw blocks)
    (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    Refine.Positive (discretize S D) (jobs blocks ys) := by
  have gp := d.geometry.gp
  rw [Finset.union_comm] at gp
  have rev := RoofSite.on_domains gp d.geometry.dis.symm cuts
    (fun x m => (d.geometry.spans x m).symm)
  intro j m
  have cols := shape
  unfold Shape at cols
  have pos := locate models j m
  rw [cols] at pos
  obtain ⟨band,mem,eq⟩ := List.mem_filterMap.mp pos
  obtain ⟨ok,above,_,below⟩ := d.complete.1.restrictions _ (List.mem_filter.mp mem).1
  cases band with
  | ordinary => cases eq
  | reversed p q =>
    cases p with
    | cut => cases eq
    | equality e =>
    cases q with
    | cut => cases eq
    | equality f =>
      obtain ⟨lo,hi⟩ := Prod.mk.inj (show (e.point.1,f.point.1) = (j.a.point.1,j.d.point.1)
        from Option.some.inj eq)
      change d.lo ≤ e.point.1 at above
      change f.point.1 ≤ d.hi at below
      rw [lo] at above
      rw [hi] at below
      refine ⟨rev.restrict above below,?_⟩
      intro x xx
      have dom : x ∈ Set.Icc d.lo d.hi := ⟨above.trans xx.1.le,xx.2.le.trans below⟩
      exact reverse_polarity d.geometry.roofSite rev d.geometry.cuts cuts
        (d.geometry.spans x dom).1 dom (ok.2.2 x ⟨lo.trans_lt xx.1,xx.2.trans_eq hi.symm⟩)

private def measure (T : Finset Point) (col : ColumnBand) :=
  openColumns (UpperChain T) col.1 col.2

private theorem volume_by_columns (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    (ys.map fun z => z.inner.length).sum = ((blocks.map Seeding.columns).map (measure T)).sum := by
  induction models with
  | nil => rfl
  | cons hit _ ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,candidate_length hit]
    rfl

private theorem measure_bands {bs : List (SiteBand S T H)} (shape : ∀ a ∈ bs, Whole a) :
    ((bs.filterMap reverseColumns).map (measure T)).sum = reverseSize T bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    have head := shape _ List.mem_cons_self
    have tail := ih (fun _ h => shape _ (.tail _ h))
    cases a with
    | ordinary z =>
      cases z with
      | inverted => cases head
      | normal => simpa [List.filterMap_cons,reverseSize,reverseColumns,SiteBand.reverseColumns] using tail
    | reversed p q =>
      cases p with
      | cut => cases head
      | equality =>
        cases q with
        | cut => cases head
        | equality =>
          rw [List.filterMap_cons_some (by rfl),List.map_cons,List.sum_cons,tail]
          rfl

theorem Shape.source_size
    (d : Repaired raw) (p : d.Packet size)
    (shape : Shape raw blocks)
    (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    (ys.map fun z => z.inner.length).sum ≤ size+2 ∧
    capacity ys + C_col_space*(1+width ys.reverse) ≤ 10+4*size+3*blocks.length := by
  have cols := shape
  unfold Shape at cols
  have length := d.packet_bound p
  rw [←measure_bands (interior_whole raw),←cols,←volume_by_columns models] at length
  have cap : capacity ys = 2*(ys.map fun z => z.inner.length).sum + 3*ys.length := by
    clear models length
    induction ys with
    | nil => simp [capacity]
    | cons y ys ih =>
      simp only [capacity,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  have lone := width_le ys.reverse
  rw [List.map_reverse,List.sum_reverse] at lone
  rw [cap,models.length_eq,C_col_space]
  omega

private theorem columns_le (L : List Point) (bs : List (SiteBand S T H)) :
    ((bs.filterMap reverseColumns).map fun u => openColumns L u.1 u.2).sum ≤
      (bs.map (SiteBand.reverseColumns L)).sum := by
  induction bs with
  | nil => exact le_rfl
  | cons band _ ih =>
    cases band with
    | ordinary => simpa [List.filterMap_cons,reverseColumns,SiteBand.reverseColumns] using ih
    | reversed a d =>
      cases a <;> cases d <;>
        simp only [List.filterMap_cons,reverseColumns,List.map_cons,List.sum_cons,SiteBand.reverseColumns]
      all_goals first | exact ih.trans (Nat.le_add_left ..) | exact Nat.add_le_add_left ih _

/-- Before any job is inspected, the packed stack already determines
the volume available to all outward shots, including descendant shots. -/
theorem Shape.band_allowance (shape : Shape raw blocks)
    (models : blocks.Forall₂ (CandidateModels b τ) ys) (L : List Point) :
    ((jobs blocks ys).map (Refine.allowance L)).sum ≤ bandVolume L raw := by
  unfold Shape at shape
  have eq : ((jobs blocks ys).map (Refine.allowance L)).reverse =
      ((blocks.map Seeding.columns).map fun u => openColumns L u.1 u.2) := by
    clear shape
    simp only [jobs,List.map_reverse,List.reverse_reverse]
    induction models with
    | nil => rfl
    | cons _ _ ih => rw [List.zipWith_cons_cons,List.map_cons,ih,List.map_cons,List.map_cons];rfl
  rw [←List.sum_reverse,eq,shape]
  exact columns_le _ _

local notation "B" => SiteBand S T H

private theorem split_count (v : List B) :
    (v.filter isForward).length + (v.filterMap reverseColumns).length ≤ v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    cases a with
    | ordinary a => cases a <;> simp [List.filter_cons,List.filterMap_cons,isForward,reverseColumns] <;> omega
    | reversed p q => cases p <;> cases q <;> simp [List.filterMap_cons,isForward,reverseColumns] <;> omega

theorem Stack.length {mode rel} (stack : Stack mode base rel h w bs.reverse zs blocks.reverse pins) :
    zs.reverse.length + blocks.length ≤ bs.length := by
  obtain ⟨left,right⟩ := stack.models
  simp only [List.reverse_reverse] at left right
  rw [←left.length_eq,←List.length_map (f:=Seeding.columns) (as:=blocks),right]
  exact (split_count _).trans ((List.length_filter_le ..).trans (SiteBand.fuse_length bs))

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
