module
public import DCH.Unified.Merger.DisjointCoreCreate.Certificate
public import DCH.Merger.ArchiveColumns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Overlay ArchiveSpace Seeding
namespace Archive

variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {p q : SiteEnd S T G} {t : Params} {ss : List SiteData}

theorem size_cell (c : HeldCell tab p q) :
    (cellPoints c).length ≤ columns S p.point.1 q.point.1 + 2 := by
  cases c with
  | payload a =>
    rw [cellPoints,List.length_map,OracleArray.Slice.length_items]
    exact rows_bound (Finset.Subset.refl _) a.valid.1
  | joined _ _ _ _ _ _ rows =>
    rw [cellPoints,List.length_map,OracleArray.Slice.length_items]
    exact rows_bound (Finset.Subset.refl _) rows

theorem size_block {hs : HeldSites tab p q} (a : aligned t hs ss) :
    slots ss ≤ columns S p.point.1 q.point.1 + 3*ss.length := by
  induction hs generalizing ss with
  | done =>
    have eq : ss = [] := a
    simp [eq,slots]
  | @step p v q c tail ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨_,_,eq,b⟩ := a
      have size := size_cell c
      rw [← eq,List.length_map] at size
      have add := ArchiveSpace.split S _ _ _ c.order.1.le tail.order
      have le := ih b
      simp only [slots,List.length_cons,List.map_cons,List.sum_cons] at le ⊢
      omega

def beforeCount (S : Finset Point) (r : ℝ) := (S.filter fun v => v.1 ≤ r).card

theorem before_mono {a b : ℝ} (S : Finset Point) (le : a ≤ b) :
    beforeCount S a ≤ beforeCount S b :=
  Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ h => h.trans le))

theorem column_count {a b : ℝ} (S : Finset Point) (le : a ≤ b) :
    beforeCount S a + columns S a b = beforeCount S b := by
  have dis : Disjoint (S.filter fun v => v.1 ≤ a) (S.filter fun v => v.1 ∈ Set.Ioc a b) :=
    Finset.disjoint_left.mpr fun _ p q => (Finset.mem_filter.mp q).2.1.not_ge (Finset.mem_filter.mp p).2
  rw [beforeCount,ArchiveSpace.columns,beforeCount,← Finset.card_union_of_disjoint dis]
  congr 1
  ext v
  simp only [Finset.mem_union,Finset.mem_filter,Set.mem_Ioc]
  grind

theorem size_groups {parts : List (HeldSegment T G tab)} {gs : List (List SiteData)}
    (rows : parts.Forall₂ (fun z block => aligned t z.cells block ∧
      SiteBand.Tiling (discretize T G) z.a.point.1 z.b.point.1 (cellBands z.cells)) gs)
    (order : (parts.map Seeding.columns).Pairwise (fun p q => p.2 ≤ q.1)) (lo : ℕ)
    (low : ∀ z ∈ parts, lo ≤ beforeCount S z.a.point.1) (cap : lo ≤ S.card) :
    slots gs.flatten + lo ≤ S.card + 3*gs.flatten.length := by
  induction rows generalizing lo with
  | nil => simpa [slots] using cap
  | @cons z block parts gs a _ ih =>
    have first := low z List.mem_cons_self
    have eq := column_count S z.cells.order
    have size := size_block a.1
    have end_ : beforeCount S z.b.point.1 ≤ S.card := Finset.card_filter_le ..
    rw [List.map_cons,List.pairwise_cons] at order
    have later := ih order.2 (beforeCount S z.b.point.1) (fun y m => before_mono S
      (order.1 (Seeding.columns y) (List.mem_map_of_mem (f:=Seeding.columns) m))) end_
    simp only [SiteEnd.point] at size eq
    simp only [slots,List.flatten_cons,List.length_append,List.map_append,List.sum_append] at size later ⊢
    omega

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
