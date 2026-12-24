module

public import DCH.Unified.Bootstrap.Functor.Descriptor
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

variable {m a : Rows 12} {keys targets : Finset ℕ} {row : Fin 12 → Word}
  {k i : ℕ} {bs tail : List ℕ} {vs : List (Slot j)} {v : Slot j} {rs : List (List (Slot j))}

theorem spine_tail (h : Arena.SpineAt 2 m (bs ++ tail)) : Arena.SpineAt 2 m tail := by
  induction bs with
  | nil => exact h
  | cons a xs ih => exact ih h.2

theorem descriptor_safe (rep : Slots12 J b tk keys m rs.flatten a)
    (h : Levels m k rs bs) (path : Arena.SpineAt 2 m (ids rs.flatten ++ tail))
    (inside : a.keys ⊆ targets) (sub : (ids rs.flatten).toFinset ⊆ targets)
    (after : tail.toFinset ⊆ targets) (mem : v ∈ rs.flatten)
    (blank : BlankFrom m 9 v.addr) (rd : m.lookup v.addr = some row) : SafeRow targets row := by
  obtain ⟨r0, r1, r3, r4, r5, r7⟩ := slot_safe rep inside sub mem rd
  obtain ⟨⟨n, r6⟩, r8⟩ := levels_safe h sub mem rd
  have r9 : row 9 = .nil := blank _ rd 9 le_rfl
  have r2 := spine_safe (targets := targets) path
    (by rw [List.toFinset_append]; exact Finset.union_subset sub after)
    (List.mem_append_left _ (by rw [ids_eq]; exact List.mem_map_of_mem mem)) rd
  intro f
  fin_cases f
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · simp [ChartIndex.Within, r5]
  · simp [ChartIndex.Within, r6]
  · exact r7
  · exact r8
  · simp [ChartIndex.Within, r9]

theorem scan_safe {prev h last : Word} {ps : List Point} {clean : Rows 12}
    {dir : JoinDelete.Physical.Directory} (path : LivePath12 dir m a prev h last ps tail clean)
    (start : ChartIndex.Within targets prev) (tkIn : a.keys ⊆ targets)
    (sub : tail.toFinset ⊆ targets) (mem : i ∈ tail)
    (blank : BlankFrom m 3 i) (rd : m.lookup i = some row) : SafeRow targets row := by
  induction path with
  | nil => contradiction
  | @cons tickets prev z r base p ps xs end_ clean read ticket back lookup _ _ _ rest ih =>
    rw [List.toFinset_cons, Finset.insert_subset_iff] at sub
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain rfl := Option.some.inj (rd.symm.trans read)
      have r0 : ChartIndex.Within targets (row 0) := by
        rw [ticket]
        intro i ptr
        obtain rfl := Word.ptr.inj ptr
        exact tkIn (Finmap.mem_of_lookup_eq_some lookup)
      have r1 : ChartIndex.Within targets (row 1) := rest.info.1.symm ▸ front_safe sub.2
      intro f
      by_cases big : 3 ≤ f.val
      · rw [blank row read f big]; simp [ChartIndex.Within]
      have low : f = 0 ∨ f = 1 ∨ f = 2 := by omega
      rcases low with rfl | rfl | rfl
      · exact r0
      · exact r1
      · exact back.symm ▸ start
    · apply ih _ _ sub.2 mem
      · intro z ptr; exact Word.ptr.inj ptr ▸ sub.1
      · rw [PolyNavAlloc.rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lookup)]
        exact tkIn

theorem Valid.tail_safe (ok : Valid J cp u x amount)
    {gs : List (List (Slot j))} (eq : x.layout.ranks = gs ++ rs)
    (tkIn : x.tickets.keys ⊆ targets) (rows : (pieces rs.flatten).keys ⊆ targets)
    (slots : (ids rs.flatten).toFinset ⊆ targets) (scan : x.layout.scan.toFinset ⊆ targets)
    (mem : i ∈ ids rs.flatten ++ x.layout.scan) (rd : x.layout.metadata.lookup i = some row) :
    SafeRow targets row := by
  rcases List.mem_append.mp mem with active | point
  · rw [ids_eq] at active
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp active
    have rep := ok.primary.slots
    have path := ok.primary.spine
    have fit := ok.primary.fit
    have table := ok.primary.table
    rw [eq, List.flatten_append] at rep
    rw [eq, List.length_append] at fit
    rw [eq] at table
    have h := levels_zero table (by rwa [List.length_append])
    simp only [Layout.spine, eq, List.flatten_append, List.map_append, ok.shape.free, List.append_nil,
      List.append_assoc, Arena.SpineAt] at path
    have tail := spine_tail (spine_tail path.2)
    have remaining : Levels x.layout.metadata gs.length rs (x.layout.buckets.drop gs.length) := by
      clear * - h fit
      generalize x.layout.buckets = bs at *
      suffices ∀ k, Levels x.layout.metadata k (gs ++ rs) bs →
          Levels x.layout.metadata (k + gs.length) rs (bs.drop gs.length) by simpa using this 0 h
      clear h
      induction gs generalizing bs with
      | nil => simp
      | cons v gs ih =>
        cases bs with
        | nil => simp at fit
        | cons b bs =>
          intro k h
          rw [List.length_cons, List.drop_succ_cons, show k + (gs.length+1) = k+1+gs.length by omega]
          exact ih bs (by simp at fit; omega) (k+1) h.2.2
    exact descriptor_safe (split_slots rep).2.2.2 remaining (by rw [ids_eq]; exact tail)
      rows slots (by simpa using scan) hv (ok.tidy.slots v (by rw [eq, List.flatten_append]; exact List.mem_append_right _ hv)) rd
  · obtain ⟨_, _, _, _, path⟩ := ok.primary.path
    exact scan_safe path (by simp [ChartIndex.Within]) tkIn scan point (ok.tidy.scan i point) rd

end DCH.Unified.Bootstrap.Functor
