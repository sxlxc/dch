module

public import DCH.Unified.Bootstrap.Functor.BootDelete
import Mathlib.Tactic

/-! Lift two fixed-epoch update programs to the full polymorphic
secondary interface, including dynamic growth and bulk teardown. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {space step : ℕ} {P Q : Code J S}

theorem wideWidth (J : PhysJoinDelete M) (S : PhysSecondary hp X) : 9 ≤ Regs J S + 8 :=
  (width J S).trans (Nat.le_add_right ..)

theorem space_positive : 1 ≤ bootSpace J S space := by unfold bootSpace; omega

theorem rate_create : 10 ≤ bootRate J S cp step := by unfold bootRate FunctorEpoch.rate; omega

theorem space_enough : residentSpace J S ≤ bootSpace J S space := by unfold bootSpace; omega

set_option maxHeartbeats 500000 in
theorem wideClear_runs {dir : Primal.Stores.Directional hp} {mon : Monotone D}
    (s : Wide J S) (owned frame : Rows 12) (r a : ℕ) (st : Resident (KernelStore M hp dir mon))
    (heap : s.heap = owned ∪ frame) (d : owned.Disjoint frame)
    (ok : Resident.At J S cp s.heap r a st owned)
    (ptr : (s.base (K := 8)).reg (low J S (rNode 2)) = .ptr r) :
    ∃ t b work, ((bootClear J S).bank 8).Runs s t work s.size ∧ t.heap = b ∪ frame ∧
      b.Disjoint frame ∧ EmptyAt t.heap r a b ∧ Preserved a owned b ∧
      work ≤ clearCost J S * (1 + owned.keys.card) := by
  have ok' : Resident.At J S cp (s.base (K := 8)).heap r a st owned := by
    simpa only [Store.base] using ok
  obtain ⟨v, b, work, run, out, sep, empty, keep, paid⟩ :=
    bootClear_runs (s.base (K := 8)) owned frame r a st heap d ok' ptr
  have go := Routine.bank_runs _ (s.extra (K := 8)) run
  rw [Store.extend_base, show (s.base (K := 8)).size = s.size from rfl] at go
  refine ⟨v.extend (s.extra (K := 8)), b, work, go, ?_, sep, ?_, keep, paid⟩
  · simpa only [Store.extend] using out
  · simpa only [Store.extend] using empty

set_option maxHeartbeats 700000 in
def assemble (dir : Primal.Stores.Directional hp) (mon : Monotone D)
    (ins : Inserts J S cp space step P) (del : Erases J S cp space step Q) :
    PhysSecondary ((Tagged.kernel M.toMergerSpec hp dir mon).heap mon)
      (ChartIndex.round M.toMergerSpec (derefIndex X) dir mon) where
  regs := Regs J S + 8
  hregs := wideWidth J S
  create := FunctorQuery.create (wideWidth J S)
  insert := bootInsert P
  delete := bootDelete Q
  clear := (bootClear J S).bank 8
  State := Resident (KernelStore M hp dir mon)
  emptyState := .empty
  model := Resident.model
  points st := st.model.live
  history st := st.model.history
  credit := Resident.credit (growth J S cp step)
  spaceC := bootSpace J S space
  rate := bootRate J S cp step
  clearC := clearCost J S
  At := Resident.At J S cp
  empty_spec := ⟨rfl, (FunctorQuery.empty_spec M dir mon).2.2.1, rfl, rfl⟩
  empty_keys := fun ok => EmptyAt.keys ok
  abstract_rep := fun ok => ok.abstract_rep
  header_mem := fun ok => ok.headers.2
  header_safe := fun ok => ok.headers.1
  closed_ptrs := fun ok => ok.closed
  at_congr := fun ok link same edit => ok.congr link same edit
  live_space := fun ok => ok.space.trans (Nat.mul_le_mul_right _ space_enough)
  create_runs := FunctorQuery.create_runs (wideWidth J S) space_positive rate_create
  insert_runs := by
    intro s owned frame r a st p heap d ok fresh ptr hx hy
    exact bootInsert_runs ins s st p heap d ok fresh ptr hx hy
  delete_runs := by
    intro s owned frame r a st p heap d ok live ptr hx hy
    exact bootDelete_runs del s st p heap d ok live ptr hx hy
  clear_runs := by
    intro s owned frame r a st heap d ok ptr
    exact wideClear_runs s owned frame r a st heap d ok ptr

end DCH.Unified.Bootstrap.Functor
