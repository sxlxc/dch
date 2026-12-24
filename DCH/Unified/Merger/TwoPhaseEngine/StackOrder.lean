module
public import DCH.Unified.Merger.TwoPhaseEngine.StackWeave
public import DCH.Unified.Merger.TwoPhaseEngine.ForestLedger
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion ArchiveWindow Exchange
namespace Second
variable {S T U : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable T}
  {τ : Params} {bs : List (SiteBand S T H)} {sta edit : List SiteData}
local notation "B" => SiteBand S T H

variable {blocks : List (HeldSegment S L tab)} {zs ys : List SiteData} {base h : Heap}
  {w : Word} {b : Bool} {mode : BandJob → HeldSegment S L tab → Prop}
  {rel : SiteBand S T H → SiteData → Prop} {l r : ℝ}

private theorem split_count (v : List B) :
    (v.filter isForward).length + (v.filterMap reverseColumns).length ≤ v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    cases a with
    | ordinary a => cases a <;> simp [List.filter_cons,List.filterMap_cons,isForward,reverseColumns] <;> omega
    | reversed p q => cases p <;> cases q <;> simp [List.filterMap_cons,isForward,reverseColumns] <;> omega

theorem stack_size (stack : CoalescingStack mode base rel h w bs.reverse zs blocks.reverse) :
    zs.reverse.length + blocks.length ≤ bs.length := by
  obtain ⟨left,right⟩ := stack.models
  simp only [List.reverse_reverse] at left right
  rw [←left.length_eq,←List.length_map (f:=Seeding.columns) (as:=blocks),right]
  exact (split_count _).trans ((List.length_filter_le ..).trans (SiteBand.fuse_length bs))

private theorem ordered_columns {v : List B} (tiles : SiteBand.Tiling U l r v) :
    ((v.filter fun x => !x.fringe).filterMap reverseColumns).Pairwise
      (fun x y => x.2 ≤ y.1) := by
  induction tiles with
  | nil => simp
  | @cons a r more _ _ rest ih =>
    rw [List.filter_cons]
    split
    · rw [List.filterMap_cons]
      split
      · exact ih
      rename_i c hc
      refine List.pairwise_cons.mpr ⟨?_,ih⟩
      intro d md
      obtain ⟨z,m,cz⟩ := List.mem_filterMap.mp md
      have low := (rest.restrictions _ (List.mem_filter.mp m).1).2.1
      have eq {e : B} {x} (he : reverseColumns e = some x) : x = (e.lo,e.hi) := by
        cases e with
        | ordinary => cases he
        | reversed u v =>
          cases u <;> cases v <;> first | cases he; rfl | cases he
      rw [eq hc,eq cz]
      exact low
    exact ih

theorem separated {V : Finset Point} {W : EdgeWindows T V} {edit events}
    (stack : CoalescingStack mode base rel h w bs.reverse zs blocks.reverse)
    (model : RoofSite S T U H l r) (tiles : SiteBand.Tiling U l r bs)
    (rows : blocks.Forall₂ (CandidateModels b τ) ys)
    (forest : Refine.Forest W τ (jobs blocks ys) edit events) :
    Refine.Separated (jobs blocks ys) ∧ events.length = (PhaseEvent.selections events).card := by
  have cols := (frames rows forest.valid).1
  have shape := stack.models.2
  simp only [List.reverse_reverse] at shape
  rw [shape] at cols
  have ordered : ((jobs blocks ys).map Refine.Job.columns).reverse.Pairwise
      (fun x y => x.2 ≤ y.1) := by
    rw [cols]
    exact ordered_columns (SiteBand.fuse_correct tiles model).tiling
  have sep : Refine.Separated (jobs blocks ys) :=
    List.pairwise_map.mp (List.pairwise_reverse.mp ordered)
  exact ⟨sep,forest.selected_count sep⟩

end Second

end DCH.Unified.Merger.TwoPhaseEngine
