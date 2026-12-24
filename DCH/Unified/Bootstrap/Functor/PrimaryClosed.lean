module

public import DCH.Unified.Bootstrap.Functor.AddPrimary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {l₀ : Layout j} {m : Rows 12} {targets : Finset ℕ} {i k : ℕ} {r : Fin 12 → Word}
  {rs : List (List (Slot j))} {bs : List ℕ}
  {H : Type} {A : Instance H D} {fr : Outer.Catalog.Frame M.toMergerSpec A j}


theorem Levels.bucket_safe (level : Levels m k rs bs)
    (inside : (ids rs.flatten).toFinset ⊆ targets)
    (mem : i ∈ bs) (rd : m.lookup i = some r) :
    ChartIndex.Within targets (r 0) ∧ ∃ n : ℕ, r 1 = .scalar n := by
  induction bs generalizing k rs with
  | nil => contradiction
  | cons z zs ih =>
    rw [show rs.flatten = rs.head?.getD [] ++ rs.tail.flatten by cases rs <;> rfl, ids_eq,
      List.map_append, List.toFinset_append, Finset.union_subset_iff] at inside
    rcases List.mem_cons.mp mem with rfl | rest
    · obtain ⟨w, read, head, len⟩ := level.1
      obtain rfl := Option.some.inj (rd.symm.trans read)
      rw [head]
      exact ⟨first_safe (by rw [ids_eq]; exact inside.1), _, len⟩
    · exact ih level.2.2 (by rw [ids_eq]; exact inside.2) rest

theorem closed_metadata (empty : l₀.free = []) (tidy : Tidy l₀)
    (spine : Arena.SpineAt 2 l₀.metadata l₀.spine)
    (footprint : l₀.metadata.keys = l₀.spine.toFinset)
    (levels : Levels l₀.metadata 0 l₀.ranks l₀.buckets)
    (stored : Slots12 J b tk ts.keys l₀.metadata l₀.ranks.flatten l₀.owned)
    (chain : ∃ row, l₀.metadata.lookup l₀.header = some row ∧
      row 3 = firstSlot l₀.ranks.flatten ∧ row 4 = Arena.front l₀.free .nil ∧
      LivePath12 (ticketDir b tk) l₀.metadata ts .nil (row 0) (row 1) l₀.points l₀.scan l₀.clean)
    (tickets : ts.keys ⊆ targets) (rows : l₀.owned.keys ⊆ targets)
    (metaIn : l₀.metadata.keys ⊆ targets) : Closed10 targets l₀.metadata := by
  have path := spine
  rw [footprint] at metaIn
  have parts : l₀.spine = l₀.header :: (l₀.buckets ++ (ids l₀.ranks.flatten ++ l₀.scan.reverse)) := by
    simp [Layout.spine, empty, ids_eq]
  have pieces := metaIn
  rw [parts] at pieces path
  simp only [List.toFinset_cons, List.toFinset_append, Finset.insert_subset_iff, Finset.union_subset_iff,
    List.toFinset_reverse] at pieces
  obtain ⟨_, _, slots, scan⟩ := pieces
  intro i r rd
  have mem : i ∈ l₀.spine := List.mem_toFinset.mp (footprint ▸
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have next := spine_safe spine metaIn mem rd
  obtain ⟨row, read, first, free, live⟩ := chain
  rw [parts] at mem
  simp only [List.mem_cons, List.mem_append, List.mem_reverse] at mem
  change SafeRow targets r
  rcases mem with rfl | bucket | slot | cell
  · obtain rfl := Option.some.inj (rd.symm.trans read)
    have h0 : ChartIndex.Within targets (r 0) := live.info.1.symm ▸ front_safe scan
    have h1 : ChartIndex.Within targets (r 1) := (scan_chain live).info.2.1.symm ▸
      front_safe (by rwa [List.toFinset_reverse])
    have h3 := first.symm ▸ first_safe slots
    rw [empty] at free
    intro f
    by_cases large : 5 ≤ f.val
    · rw [tidy.header _ rd f large]; simp [ChartIndex.Within]
    have low : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by omega
    rcases low with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact next
    · exact h3
    · change ChartIndex.Within targets (r 4); simp [free, Arena.front, ChartIndex.Within]
  · obtain ⟨h0, _, h1⟩ := levels.bucket_safe slots bucket rd
    intro f
    by_cases large : 3 ≤ f.val
    · rw [tidy.buckets _ bucket _ rd f large]; simp [ChartIndex.Within]
    have low : f = 0 ∨ f = 1 ∨ f = 2 := by omega
    rcases low with rfl | rfl | rfl
    · exact h0
    · change ChartIndex.Within targets (r 1); simp [h1, ChartIndex.Within]
    · exact next
  · rw [ids_eq] at slot
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp slot
    exact descriptor_safe stored levels (spine_tail path.2) rows slots
      (by rwa [List.toFinset_reverse]) hv (tidy.slots _ hv) rd
  · exact scan_safe live (by simp [ChartIndex.Within]) tickets scan cell (tidy.scan i cell) rd

theorem closed_primary (sh : RankShape l₀) (tidy : Tidy l₀)
    (rep : PrimaryRep12 J fr b tk ts o hd l₀)
    (tickets : ts.keys ⊆ targets) (rows : o.keys ⊆ targets) :
    Closed10 targets o := by
  rw [rep.heap] at rows ⊢
  rw [Finmap.keys_union, Finset.union_subset_iff] at rows
  exact closed10_union (slots_closed rep.slots tickets rows.1)
    (closed_metadata sh.free tidy rep.spine rep.keys (levels_zero rep.table rep.fit) rep.slots
      rep.path tickets rows.1 rows.2)

end DCH.Unified.Bootstrap.Functor
