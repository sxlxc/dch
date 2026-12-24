module
public import DCH.Unified.Merger.TwoPhaseEngine.WalkCredit
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine DCH.Merger DisjointCore DisjointCoreTwoPhase Overlay PerturbCmp
open ArchiveWindow Fusion CertRefine Refine
open scoped Classical

variable {S T : Finset Point} {H K : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S K tab)} {ys zs : List SiteData}
  {raw : List (SiteBand S T H)} {base h : TieBookWrapper.Heap} {w : Word}
  {mode : BandJob → HeldSegment S K tab → Prop} {rel : SiteBand S T H → SiteData → Prop}
  {τ : Params} {b : Bool} {x : Data}

def blockRays (blocks : List (HeldSegment S K tab)) :=
  (blocks.map fun z => (pendingVertices T z.a.point.1 z.b.point.1).card).sum

theorem rayCount_eq (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    rayCount (jobs blocks ys) = blockRays blocks := by
  simp only [rayCount,jobs,List.map_reverse,List.sum_reverse,blockRays]
  induction models with
  | nil => rfl
  | cons hit _ ih =>
    rw [List.zipWith_cons_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    rfl

theorem Repaired.blockRays_le (d : Repaired raw) {size : ℕ} (p : d.Packet size)
    (stack : CoalescingStack mode base rel h w raw.reverse zs blocks.reverse)
    (models : blocks.Forall₂ (CandidateModels b τ) ys) : blockRays blocks ≤ size + 2 := by
  apply le_trans _ (d.source_size p stack models).1
  clear stack
  unfold blockRays
  induction models with
  | nil => exact le_rfl
  | @cons a z _ _ model _ ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    have sub : pendingVertices T a.a.point.1 a.b.point.1 ⊆
        (z.inner.map (Loc.eval τ)).toFinset := by
      rw [model.2.2.1]
      intro v mv
      obtain ⟨m,lo,hi⟩ := Finset.mem_filter.mp mv
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨mem_upperChain.mpr (mem_vertexFinset.mp m),decide_eq_true ⟨lo.le,hi.le⟩⟩)
    simpa only [List.length_map] using (Finset.card_le_card sub).trans (List.toFinset_card_le _)

/-- Local cursor walk fuel summed over reverse blocks: depends only on each
block's clipped-roof span and pending pivots, with zero global chain-length factor. -/
def blockWalkFuel (blocks : List (HeldSegment S K tab)) :=
  Wing.rate * (blocks.map fun z =>
    (openColumns (UpperChain (discretize S K)) z.a.point.1 z.b.point.1 + 2) *
      (pendingVertices T z.a.point.1 z.b.point.1).card).sum

theorem walkCredit_eq (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    walkCredit S K (jobs blocks ys) = blockWalkFuel blocks := by
  simp only [walkCredit,jobs,List.map_reverse,List.sum_reverse,blockWalkFuel]
  induction models with
  | nil => simp
  | cons hit _ ih =>
    rw [List.zipWith_cons_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add]
    rfl

theorem blockWalkFuel_le_bandVolume
    (stack : CoalescingStack mode base rel h w raw.reverse zs blocks.reverse)
    (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    blockWalkFuel blocks ≤ Wing.rate * ((bandVolume (UpperChain (discretize S K)) raw + 2) * blockRays blocks) := by
  have hAll := band_allowance stack models (UpperChain (discretize S K))
  have hEq : (blocks.map fun z => openColumns (UpperChain (discretize S K)) z.a.point.1 z.b.point.1).sum =
      ((jobs blocks ys).map (Refine.allowance (UpperChain (discretize S K)))).sum := by
    simp only [jobs,List.map_reverse,List.sum_reverse]
    clear stack hAll
    induction models with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.zipWith_cons_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]; rfl
  have hSum : (blocks.map fun z => openColumns (UpperChain (discretize S K)) z.a.point.1 z.b.point.1).sum ≤
      bandVolume (UpperChain (discretize S K)) raw := hEq.trans_le hAll
  refine Nat.mul_le_mul_left _ ?_
  clear stack models hAll hEq
  induction blocks with
  | nil => simp [blockRays]
  | cons z bs ih =>
    simp only [List.map_cons,List.sum_cons,blockRays] at hSum ⊢
    have h1 : (openColumns (UpperChain (discretize S K)) z.a.point.1 z.b.point.1 + 2) *
        (pendingVertices T z.a.point.1 z.b.point.1).card ≤
        (bandVolume (UpperChain (discretize S K)) raw + 2) * (pendingVertices T z.a.point.1 z.b.point.1).card :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 := ih (by omega)
    simp only [blockRays] at h2
    rw [Nat.mul_add]
    omega

/-- The fuel depends only on the stack before packing, with zero global
chain-length factor. An empty queue or a queue with no interior pivot has zero fuel. -/
def reverseFuel (raw : List (SiteBand S T H)) (blocks : List (HeldSegment S K tab)) :=
  if blockRays blocks = 0 then 0
  else bandVolume (UpperChain S) raw + blockWalkFuel blocks

theorem reverseFuel_credit (models : blocks.Forall₂ (CandidateModels b τ) ys)
    (pos : 0 < rayCount (jobs blocks ys)) :
    bandVolume (UpperChain S) raw + walkCredit S K (jobs blocks ys) ≤
      reverseFuel raw blocks := by
  rw [rayCount_eq models] at pos
  rw [walkCredit_eq models,reverseFuel,ite_eq_right (Nat.ne_of_gt pos)]

end DCH.Unified.Merger.TwoPhaseEngine.Second
