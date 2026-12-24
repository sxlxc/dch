module

public import DCH.Unified.Bootstrap.Functor.InitPrimary
import Mathlib.Tactic

/-! Empty-epoch representation, including the primary's nonempty metadata
spine and the two initial symbolic balances. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic CostShadow FunctorEpoch

def seedImage (S : PhysSecondary hp X) (a : Rows 12) (l : Layout j) : Image S j :=
  ⟨∅, ∅, ticketEmptyState, .nil, .nil, .nil, .nil, a, l,
    ⟨Registry.Native.emptyDirectory, Registry.Native.emptyExtra, fun _ => 0, fun _ => 0,
      fun _ => 0, fun _ => ⟨∅, 0, .nil, []⟩, ∅, .nil, .nil, []⟩,
    fun _ => ⟨0, S.emptyState, ∅⟩, fun _ => 0, fun _ => 0, .nil, []⟩

abbrev initial (M : PhysMerger) (hp : Parametric.Heap V D) (j : ℕ) : Phase M hp j :=
  (Tagged.init M.toMergerSpec hp.toVerticalHeap j).ret

def seedBalance (M : PhysMerger) (S : PhysSecondary hp X) (cp j : ℕ) :=
  localCredit S cp 0 0 (initial M hp j).data.balance
    (TaggedPhase.empty M.toMergerSpec (costHeap D) .empty j).balance

def seedRate (M : PhysMerger) (S : PhysSecondary hp X) (cp : ℕ) :=
  cp * symbolicFee M.toMergerSpec hp.toVerticalHeap +
    runRate S * symbolicFee M.toMergerSpec (costHeap D)

theorem seed_paid (M : PhysMerger) (S : PhysSecondary hp X) (cp j : ℕ) :
    seedBalance M S cp j ≤ seedRate M S cp * (2 ^ j * (j + 1)) :=
  seed_credit S M.toMergerSpec cp j

theorem seed_data (S : PhysSecondary hp X) (a : Rows 12) (l : Layout j) :
    (seedImage S a l).data = a := by simp [Image.data, Image.owned, seedImage]

theorem seed_valid (S : PhysSecondary hp X) (cp : ℕ) {a : Rows 12} {l : Layout j} {w : Word}
    (rep : PrimaryRep12 J (initial M hp j).data.frame TicketBook.empty ticketEmptyState.tkAddr ∅ a w l)
    (card : a.keys.card = rankCapacity j + 1) (ranks : l.ranks = []) (pts : l.points = []) (clean : l.clean = ∅)
    (shape : RankShape l) (tidy : Tidy l)
    (closed : Closed10 a.keys a) (last : Arena.front l.buckets.reverse w = .ptr l.anchor) :
    Valid J cp (initial M hp j) (seedImage S a l) (seedBalance M S cp j) := by
  have nav : (seedImage S a l).navigation (initial M hp j) ∅ := by
    unfold Image.navigation
    change NavRep S _ _ _ _ _ _ _ _ _ _ _ ∅ (∅ ∪ (∅ : Rows 12)) _ (Finset.range 0) _ _ _ _ _ _ _
    rw [Finmap.empty_union, Finset.range_zero]
    exact NavRep.empty S (by simp)
  have sub : l.metadata.keys ⊆ a.keys := by
    rw [rep.heap, Finmap.keys_union]; exact Finset.subset_union_right
  have anchor : l.anchor ∈ a.keys := sub (Finmap.mem_keys.mpr rep.anchor_mem)
  have head : l.header ∈ a.keys := sub (by rw [rep.keys]; simp [Layout.spine])
  rw [rep.root] at last rep
  refine ⟨by simp [seedImage, rows_disjoint_iff_keys], by simp [Image.owned, seedImage, rows_disjoint_iff_keys], ticketRep12_empty,
    rep, shape, tidy, pts, nav, ?_, ?_, trivial, trivial, ?_, fun _ _ _ => rfl, BucketMemory.empty_valid _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (seedImage S a l).navigation _ l.clean
    rw [clean]; exact nav
  · change Closed10 (l.clean ∪ (∅ : Rows 12)).keys (l.clean ∪ ∅)
    simp [clean, Closed10]
  · intro i hi; exact (List.not_mem_nil hi).elim
  · intro i hi; exact (Finset.notMem_empty i hi).elim
  · intro k
    rw [seed_data]
    fin_cases k <;> simp [Image.bank, Image.last, Image.head, seedImage, ChartIndex.Within,
      last, head, anchor]
  · intro i v rd; exact (Finmap.notMem_empty (Finmap.mem_of_lookup_eq_some rd)).elim
  · intro k ref m; exact (Finset.notMem_empty ref m).elim
  · rw [seed_data]; exact closed
  · refine ⟨_, mirror_empty M.toMergerSpec hp.toVerticalHeap .empty j, ?_⟩
    simp only [seedBalance, Image.balance, Image.runImage, seedImage, Layout.bank, ranks,
      primaryCredit, card, Nat.sub_self, Nat.mul_zero, Nat.add_zero, tournamentBank, RunImage.credit, PolyFleet.fleetCredit, Finset.sum_empty]
    rfl

  · intro k ref m; exact (Finset.notMem_empty ref m).elim
  · intro i v rd; exact (Finmap.notMem_empty (Finmap.mem_of_lookup_eq_some rd)).elim

end DCH.Unified.Bootstrap.Functor
