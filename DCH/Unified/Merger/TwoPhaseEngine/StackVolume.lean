module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardSlab
public import DCH.Unified.Merger.TwoPhaseEngine.SourceCharge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion ArchiveWindow Historical
namespace Second
variable {S T : Finset Point} {H K : Finset Shortcut} {tab : CandidateTable T}
  {raw : List (SiteBand S T H)} {blocks : List (HeldSegment S K tab)}
  {ys zs : List SiteData} {size : ℕ} {τ : Params} {b : Bool}

/-- Only the original splice and guards are used to confine the
reversed columns. No choice of splitter rank enters this predicate. -/
def Repaired.Packet (d : Repaired raw) (n : ℕ) :=
  d.U = discretize T H ∧ ∃ (v : SpliceView) (V : Finset Point) (l r : Point),
    v.Valid V T ∧ v.leftEnd = some l ∧ v.rightEnd = some r ∧ v.fresh.length = n ∧
    Wings v S V H d.lo d.hi ∧
    ∀ x ∈ Set.Icc d.lo d.hi, Spans (UpperChain (discretize V H)) x

theorem Repaired.packet_bound (d : Repaired raw) (p : d.Packet size) :
    reverseSize T (interiorBands raw) ≤ size + 2 := by
  obtain ⟨eq,v,V,l,r,edit,left,right,rfl,wings,span⟩ := p
  have tile := d.complete.1
  rw [eq] at tile
  have whole := reversed_packet tile edit left right wings span
  have sub : (interiorBands raw).Sublist (SiteBand.fuse raw) := List.filter_sublist
  exact ((sub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans whole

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

theorem Repaired.source_size {f h : Heap} {w : Word} {mode rel}
    (d : Repaired raw) (p : d.Packet size)
    (stack : CoalescingStack mode f rel h w raw.reverse zs blocks.reverse)
    (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    (ys.map fun z => z.inner.length).sum ≤ size+2 ∧
    capacity ys + C_col_space*(1+width ys.reverse) ≤ 10+4*size+3*blocks.length := by
  have cols := stack.models.2
  simp only [List.reverse_reverse] at cols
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

end Second

end DCH.Unified.Merger.TwoPhaseEngine
