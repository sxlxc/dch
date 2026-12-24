module

public import DCH.Unified.Bootstrap.Functor.BootInsert
import Mathlib.Tactic

/-! A live deletion uses the same level and history as its input. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {r a space step : ℕ} {owned frame : Rows 12}
  {dir : Primal.Stores.Directional hp} {mon : Monotone D} {P : Code J S}

def bootDelete (P : Code J S) : WideCode J S := P.bank 8

theorem finish_remove {T : ℕ → Type} {E : ℕ → ℕ} {K : EpochUpdates T E} (st : K.Store)
    (p : Point) (live : p ∈ st.live) : (st.delete p).ret = (st.remove p live).ret := by
  simp only [EpochUpdates.Store.delete, dite_eq_left ((K.find_ok st.data p st.large).1.mpr live)]

set_option maxHeartbeats 500000 in
theorem bootDelete_runs (del : Erases J S cp space step P)
    (s : Wide J S) (st : Resident (KernelStore M hp dir mon)) (p : Point)
    (heap : s.heap = owned ∪ frame) (d : owned.Disjoint frame)
    (ok : Resident.At J S cp s.heap r a st owned) (live : p ∈ st.model.live)
    (ptr : (s.base (K := 8)).reg (low J S (rNode 2)) = .ptr r) (hx : (s.base (K := 8)).reg (low J S (rX 2)) = .scalar p.1)
    (hy : (s.base (K := 8)).reg (low J S (rY 2)) = .scalar p.2) :
    let G := growth J S cp step
    ∃ t b, ∃ st' : Resident (KernelStore M hp dir mon), ∃ work, (bootDelete P).Runs s t work
      (bootSpace J S space * (1+st.model.history) + frame.keys.card) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ Resident.At J S cp t.heap r a st' b ∧
      st'.model = (st.model.delete p).ret ∧ st'.model.live = st.model.live.erase p ∧
      st'.model.history = st.model.history ∧ Preserved a owned b ∧
      work + st'.credit G ≤ st.credit G + bootRate J S cp step * (Parametric.boost D st.model.history + logBudget (st.model.history+1)) := by
  cases st with
  | empty =>
    have h := (FunctorQuery.empty_spec M dir mon).2.2.1
    exact (Finset.notMem_empty p (h ▸ live)).elim
  | active m old =>
    obtain ⟨y, b, final, work, run, out, df, good, keep, pay⟩ :=
      del m.data p m.large live (s.base (K := 8)) heap d ok.2 m.fits ptr hx hy
    have go := Routine.bank_runs _ (s.extra (K := 8)) run
    rw [Store.extend_base] at go
    have bound := (step_space (J := J) (S := S) (space := space) m.level).1
    let z := (m.remove p live).ret
    have eq : z = (m.delete p).ret := (finish_remove m p live).symm
    have pts : z.live = m.live.erase p := (m.remove_ok p live mon).2.1
    have cost := pay.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show step ≤ bootStep step by
      unfold bootStep; omega)) old)
    have budget := FunctorEpoch.delete_runs (G := growth J S cp step) (seed := seedRate M S cp)
      mon m.level (fun zero => (ok.1.ne' zero).elim) cost
    refine ⟨y.extend (s.extra (K := 8)), b, Resident.active z final, work,
      go.mono le_rfl (Nat.add_le_add_right bound _), ?_, df, ⟨ok.1, ?_⟩, eq, pts, rfl, keep, budget⟩
    · simpa only [Store.extend] using out
    · simp only [Store.extend, z, EpochUpdates.Store.remove]
      exact good

end DCH.Unified.Bootstrap.Functor
