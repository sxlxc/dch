module

public import DCH.Unified.Bootstrap.Functor.TicketOps
import Mathlib.Tactic

/-! Pointer closure at the boundary between dictionary insertion and
the primary merger. The ambient heap need not itself be closed. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {p : Point} {ts : Rows 12} {dir : TicketState} {t : Mem J S}

theorem Valid.data_apart (ok : Valid J cp u x amount) :
    x.tickets.Disjoint (x.rest ∪ x.prim) :=
  rows_disjoint_union_right.mpr ⟨ok.separate, (rows_disjoint_union_left.mp ok.apart).1⟩

theorem extend_closed {old next rest : Rows 12} (closed : Closed10 (old ∪ rest).keys (old ∪ rest))
    (sep : old.Disjoint rest) (inc : old.keys ⊆ next.keys)
    (small : Closed6 next.keys next)
    (upper : ∀ i row, next.lookup i = some row → Upper (next ∪ rest).keys row) :
    Closed10 (next ∪ rest).keys (next ∪ rest) := by
  have sub : (old ∪ rest).keys ⊆ (next ∪ rest).keys := by
    rw [Finmap.keys_union, Finmap.keys_union]
    exact Finset.union_subset_union inc (Finset.Subset.refl _)
  apply closed10_union
  · intro i row rd f a ptr
    by_cases hi : 6 ≤ f.val
    · exact upper i row rd f hi a ptr
    · rw [Finmap.keys_union]
      exact Finset.mem_union_left _ (small i row rd ⟨f.val, by omega⟩ a ptr)
  · intro i row rd f a ptr
    have absent : i ∉ old := fun present => sep i present (Finmap.mem_of_lookup_eq_some rd)
    exact sub (closed i row (by rw [Finmap.lookup_union_right absent, rd]) f a ptr)

theorem Issued.upper (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount) :
    ∀ i row, ts.lookup i = some row → Upper (ts ∪ (x.rest ∪ x.prim)).keys row := by
  have sub : x.data.keys ⊆ (ts ∪ (x.rest ∪ x.prim)).keys := by
    rw [Image.data, Image.owned, rows_union_assoc, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union]
    exact Finset.union_subset_union iss.marks.inc (Finset.Subset.refl _)
  intro i row rd f hi a ptr
  let k : Fin 6 := ⟨f.val - 6, by omega⟩
  have pos : Fin.castAdd 2 f = Fin.natAdd 6 k := by ext; simp [k]; omega
  rw [pos] at ptr
  by_cases mem : i ∈ x.tickets.keys
  · obtain ⟨old, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    rw [iss.same i mem old row read rd k, ← pos] at ptr
    exact sub (ok.ticket i old read f hi a ptr)
  · rw [iss.fresh i (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, mem⟩) row rd k] at ptr
    contradiction

theorem Issued.closed (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount) :
    Closed10 (ts ∪ (x.rest ∪ x.prim)).keys (ts ∪ (x.rest ∪ x.prim)) := by
  have cl := ok.data_closed
  rw [Image.data, Image.owned, rows_union_assoc] at cl
  exact extend_closed cl ok.data_apart iss.marks.inc
    (TicketRep12.closed6 iss.book) (iss.upper ok)

theorem Issued.safe (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    {frame : Rows 12} (s : PointerMachine.Store (J.regs + 1) 12)
    (heap : s.heap = (ts ∪ (x.rest ∪ x.prim)) ∪ frame)
    (sep : (ts ∪ (x.rest ∪ x.prim)).Disjoint frame)
    (args : ∀ i : Fin J.regs, s.base.reg i = .nil ∨ s.base.reg i = t.reg (ticketMap J S 18)) :
    CallSafe12 s := by
  refine ⟨_, _, heap, sep, ?_, iss.closed ok⟩
  intro i a ptr
  rcases args i with nil | ticket
  · rw [nil] at ptr; contradiction
  · rw [ticket, iss.addr] at ptr
    obtain rfl := Word.ptr.inj ptr
    obtain ⟨_, read, _⟩ := TicketRep12.pointAt12 iss.book (u.book.intern_ok p).2.1
    rw [Finmap.keys_union]
    exact Finset.mem_union_left _ (Finmap.mem_of_lookup_eq_some read)

theorem primary_floor (ok : Valid J cp u x amount) :
    rankCapacity j + 1 ≤ x.prim.keys.card := by
  rw [ok.primary.heap, rows_union_card ok.primary.separate, ok.primary.keys,
    List.toFinset_card_of_nodup ok.primary.unique]
  simp only [Layout.spine, List.length_cons, List.length_append, ok.primary.count]
  omega

end DCH.Unified.Bootstrap.Functor
