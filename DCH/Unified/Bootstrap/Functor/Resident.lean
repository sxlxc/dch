module

public import DCH.Unified.Bootstrap.Functor.EpochState
import Mathlib.Tactic

/-! The public state retains the exact kernel store and a physical balance.
The empty constructor represents the single attached header. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open FunctorQuery PrimaryTicket

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {S : PhysSecondary hp X} {M : PhysMerger}
  {J : PhysJoinDelete M} {cp : ℕ} {h h' owned owned' : Rows 12} {r a : ℕ}
  {dir : Primal.Stores.Directional hp} {mon : Monotone D}

abbrev KernelStore (M : PhysMerger) (hp : Parametric.Heap V D)
    (dir : Primal.Stores.Directional hp) (mon : Monotone D) :=
  (Tagged.kernel M.toMergerSpec hp dir mon).Store

inductive Resident (T : Type)
  | empty
  | active (store : T) (amount : ℕ)

namespace Resident

def model : Resident (KernelStore M hp dir mon) → KernelStore M hp dir mon
  | .empty => ((Tagged.kernel M.toMergerSpec hp dir mon).heap mon).empty
  | .active st _ => st

def credit (G : ℕ) : Resident (KernelStore M hp dir mon) → ℕ
  | .empty => 0
  | .active st n => FunctorEpoch.credit G st.exponent st.history n

def At (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp : ℕ)
    (h : Rows 12) (r a : ℕ) (st : Resident (KernelStore M hp dir mon)) (owned : Rows 12) : Prop :=
  match st with
  | .empty => EmptyAt h r a owned
  | .active s amount => 0 < s.history ∧ Active J S cp s.data s.history amount h r a owned

variable {st : Resident (KernelStore M hp dir mon)}

theorem At.congr (ok : At J S cp h r a st owned) (link : Attached h' r a)
    (same : ∀ i, i ≠ a → owned'.lookup i = owned.lookup i)
    (edit : ∀ oldA, owned.lookup a = some oldA →
      ∃ newA, owned'.lookup a = some newA ∧
        ∀ f : Fin 12, f ≠ 3 → f ≠ 5 → f ≠ 10 → f ≠ 11 → newA f = oldA f) :
    At J S cp h' r a st owned' := by
  cases st with
  | empty => exact at_congr (show EmptyAt h r a owned from ok) link same edit
  | active s n => exact ⟨ok.1, at_congr ok.2 link same edit⟩

theorem At.closed (ok : At J S cp h r a st owned) :
    ∀ i w, owned.lookup i = some w →
      ∀ f : Fin 10, (i = a → f ≠ 3 ∧ f ≠ 5) →
        ∀ k, w (Fin.castAdd 2 f) = .ptr k → k ∈ owned.keys ∧ k ≠ a := by
  cases st with
  | empty => exact EmptyAt.closed_ptrs ok
  | active s n => exact Active.closed ok.2

theorem At.space (ok : At J S cp h r a st owned) :
    owned.keys.card ≤ residentSpace J S * (1 + st.model.history) := by
  cases st with
  | empty =>
    change owned.keys.card ≤ residentSpace J S * (1 + 0)
    rw [EmptyAt.keys ok, Finset.card_singleton, Nat.add_zero, Nat.mul_one]
    exact Nat.le_add_right 1 2 |>.trans (Nat.le_add_right ..)
  | active s n =>
    exact Active.space ok.2 (s.level ▸ epochIndex_space _) s.fits

theorem At.headers (ok : At J S cp h r a st owned) :
    HeaderSafe owned a ∧ a ∈ owned.keys ∧ r ∉ owned.keys ∧ Attached h r a ∧
      ∃ row, owned.lookup a = some row ∧ row 4 = .scalar st.model.history ∧
        (ChartIndex.round M.toMergerSpec (derefIndex X) dir mon).At
          (Barrier.projectN 8 owned) (row 0) st.model st.model.live := by
  cases st with
  | empty =>
    obtain ⟨mem, out, link, row, rd, hist, qry⟩ := EmptyAt.header_mem ok M X dir mon
    exact ⟨EmptyAt.safe ok, mem, out, link, row, rd, by change row 4 = .scalar ((0 : ℕ) : ℝ); simpa using hist,
      (FunctorQuery.empty_spec M dir mon).2.2.1.symm ▸ qry⟩
  | active s n =>
    obtain ⟨_, link, _, row, fresh, split, out, hist, _, x, cab, xs, pack, rfl, query, nodes⟩ := ok
    have read : owned.lookup a = some row := by rw [split, Finmap.lookup_insert]
    have absent : a ∉ x.owned := fun m => fresh (Finmap.mem_union.mpr
      (.inr (Finmap.mem_union.mpr (.inl m))))
    rw [Image.data, ← rows_union_assoc] at split
    have sub := subheap_parts split absent (rows_disjoint_union_right.mp pack.dis).1
    refine ⟨headerSafe_of_navRep pack.nav sub read query pack.chain nodes,
      Finmap.mem_of_lookup_eq_some read, out, link, row, read, hist, ?_⟩
    rw [query]
    exact round_at s pack.nav sub

theorem At.abstract_rep (_ok : At J S cp h r a st owned) :
    ((Tagged.kernel M.toMergerSpec hp dir mon).heap mon).rep st.model st.model.live st.model.history :=
  ⟨rfl, rfl⟩

end Resident
end DCH.Unified.Bootstrap.Functor
