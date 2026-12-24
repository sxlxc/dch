module

public import DCH.Unified.Bootstrap.Functor.SlotHeap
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

open PrimaryChunkDLL

variable {v : Slot j} {keys targets : Finset ℕ} {a m : Rows 12} {vs : List (Slot j)}

theorem widen {small big : Finset ℕ} (h : Closed10 small a) (sub : small ⊆ big) :
    Closed10 big a := fun i r rd f k ptr => sub (h i r rd f k ptr)

theorem stored_links (st : Slot.Stored J b tk keys v) :
    v.root ∈ v.blockRows.keys ∧ ChartIndex.Within v.chunkRows.keys v.rb ∧
    ChartIndex.Within v.chunkRows.keys v.first ∧ ChartIndex.Within v.chunkRows.keys v.last := by
  obtain ⟨_, rd, _⟩ := J.root_chain st.1
  refine ⟨by simpa using Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd), ?_⟩
  obtain ⟨rb, ch, pt, t, es, eq, _, _, _, _, _, _, dll, root, names, _⟩ := st.2.1
  rw [eq, Finmap.keys_union, Finmap.keys_union, names, root]
  constructor
  · intro i ptr
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (by
      cases t <;> simp_all only [DCH.Columns.TreeMachine.root, DCH.Columns.TreeMachine.names,
        Word.ptr.injEq, reduceCtorEq, Finset.mem_insert, true_or]))
  rcases dll.ends with ⟨_, _, _, head, tail⟩ | ⟨_, _, _, _, _, _, head, tail, hr, _, _, tr, _⟩
  · rw [head, tail]; simp [ChartIndex.Within]
  · rw [head, tail]
    constructor
    · intro i e
      obtain rfl := Word.ptr.inj e
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finmap.mem_of_lookup_eq_some hr))
    · intro i e
      obtain rfl := Word.ptr.inj e
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finmap.mem_of_lookup_eq_some tr))

theorem slot_closed (st : Slot.Stored J b tk keys v) (inTk : keys ⊆ targets)
    (inBlock : v.blockRows.keys ⊆ targets) (inTree : v.chunkRows.keys ⊆ targets) :
    Closed10 targets v.blockRows ∧ Closed10 targets v.chunkRows := by
  refine ⟨?_, widen st.2.1.closed10 (Finset.union_subset inTree inTk)⟩
  intro i r rd k a ptr
  have read : (Barrier.projectN 2 v.blockRows).lookup i = some (Barrier.projectRow 2 r) := by
    rw [Barrier.projectN_lookup, rd]; rfl
  rcases J.closed_ptrs st.1 i _ read k a ptr with mem | ⟨p, hp, rfl⟩
  · exact inBlock (by simpa using mem)
  · exact inTk (st.2.2.2.2 p hp).2

theorem slots_closed (rep : Slots12 J b tk keys m vs a) (inTk : keys ⊆ targets)
    (inc : a.keys ⊆ targets) : Closed10 targets a := by
  induction rep with
  | nil => intro i r rd; simp at rd
  | cons st _ _ _ _ ih =>
    simp only [Finmap.keys_union, Finset.union_subset_iff] at inc
    obtain ⟨blocks, trees⟩ := slot_closed st inTk inc.2.1 inc.1
    exact closed10_union trees (closed10_union blocks (ih inc.2.2))

end DCH.Unified.Bootstrap.Functor
