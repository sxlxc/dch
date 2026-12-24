module

public import DCH.Kinetic.PrimaryJoin

/-! Before combining two blocks, rebuild each block on only its live
coordinates. At an internal node a surviving old vertex stays visible.
Every additional live vertex exposed by filtering releases four units of
the old level credit, which pays for its new occurrence in a merger input. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.CleanBlock

open Merger JoinDelete Finset

def allLive (_ : Point) := true

def remaining (live : Point → Bool) (S : Finset Point) := S.filter (fun p => live p = true)

theorem survivors_visible (live : Point → Bool) (S : Finset Point) :
    liveCount live (UpperChain S) ≤ ((UpperChain (remaining live S)).length : ℤ) := by
  have nodup := (upperChain_increasing S).imp (fun h e => h.ne (congrArg Prod.fst e))
  have inc : ((UpperChain S).filter live).toFinset ⊆ vertexFinset (remaining live S) := by
    intro q h
    obtain ⟨v,a⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    exact visible_in_child (filter_subset ..) (mem_filter.mpr ⟨upperVertices_subset _ (mem_upperChain.mp v),a⟩)
      (mem_vertexFinset.mpr (mem_upperChain.mp v))
  have size := card_le_card inc
  rw [List.toFinset_card_of_nodup (nodup.filter live),←chain_length] at size
  exact Int.ofNat_le.mpr size

theorem reserve_level (live : Point → Bool) (S : Finset Point) :
    4*levelCredit allLive (remaining live S) + 3*((UpperChain (remaining live S)).length : ℤ) ≤
      4*levelCredit live S + 3*((UpperChain S).length : ℤ) := by
  have surv := survivors_visible live S
  have parts := count_partition live (UpperChain S)
  have pos : 0 ≤ deadCount live (UpperChain S) := Int.natCast_nonneg _
  unfold levelCredit
  simp [show allLive = fun _ => true from rfl,liveCount,deadCount]
  change 4*(8*((remaining live S).card:ℤ)-4*((UpperChain (remaining live S)).length:ℤ))+
    3*((UpperChain (remaining live S)).length:ℤ) ≤
      4*(8*((remaining live S).card:ℤ)-4*liveCount live (UpperChain S)+4*deadCount live (UpperChain S))+
        3*((UpperChain S).length:ℤ)
  omega

theorem reserve_leaf (live : Point → Bool) (S : Finset Point) :
    levelCredit allLive (remaining live S) + ((UpperChain (remaining live S)).length : ℤ) ≤
      levelCredit live S + ((UpperChain S).length : ℤ) := by
  have surv := survivors_visible live S
  have parts := count_partition live (UpperChain S)
  have pos : 0 ≤ deadCount live (UpperChain S) := Int.natCast_nonneg _
  unfold levelCredit
  simp [show allLive = fun _ => true from rfl,liveCount,deadCount]
  change 8*((remaining live S).card:ℤ)-4*((UpperChain (remaining live S)).length:ℤ)+
    ((UpperChain (remaining live S)).length:ℤ) ≤
      8*((remaining live S).card:ℤ)-4*liveCount live (UpperChain S)+4*deadCount live (UpperChain S)+
        ((UpperChain S).length:ℤ)
  omega

theorem filter_contents (live : Point → Bool) (xs : List Point) :
    (xs.filter live).toFinset = remaining live xs.toFinset := by ext p; simp [remaining]

theorem filter_chain (live : Point → Bool) (xs : List Point) (old : xs = UpperChain xs.toFinset) :
    xs.filter live = UpperChain (xs.filter live).toFinset := by
  have sorted := upperChain_increasing xs.toFinset
  rw [←old] at sorted
  have kept := sorted.filter live
  have newSort := upperChain_increasing (xs.filter live).toFinset
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (h.asymm k).elim) kept newSort
  apply (List.perm_ext_iff_of_nodup (kept.imp fun h he => h.ne (congrArg Prod.fst he))
    (newSort.imp fun h he => h.ne (congrArg Prod.fst he))).mpr
  intro p
  rw [mem_upperChain]
  constructor
  · intro h
    have mem := (List.mem_filter.mp h).1
    exact mem_vertexFinset.mp (visible_in_child (fun _ hh => List.mem_toFinset.mpr
      (List.mem_filter.mp (List.mem_toFinset.mp hh)).1)
      (List.mem_toFinset.mpr h) (mem_vertexFinset.mpr (mem_upperChain.mp (old ▸ mem))))
  · exact fun hv => List.mem_toFinset.mp (upperVertices_subset _ hv)

theorem leaf_reserve (live : Point → Bool) (xs : List Point) :
    leafCredit allLive (xs.filter live) ≤ leafCredit live xs := by
  have h : 0 ≤ deadCount live xs := Int.natCast_nonneg _
  unfold leafCredit
  change 2*liveCount allLive (xs.filter live) + 6*deadCount allLive (xs.filter live) ≤ _
  simp [allLive,liveCount,deadCount]

end DCH.Kinetic.CleanBlock
