module

public import DCH.Unified.Bootstrap.Functor.BeforeGrowth
import Mathlib.Tactic

/-! The public insert program combines the local charge and the
amortized doubling charge, including the lazy first operation. -/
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

def bootInsert (P : Code J S) : WideCode J S :=
  .seq (Reload.cursor _ 7) ((beforeGrowth P).bank 8) (finishGrowth P)

def bootRate (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp step : ℕ) :=
  FunctorEpoch.rate D (bootStep step) (seedRate M S cp) (growth J S cp step)

theorem finish_add {T : ℕ → Type} {E : ℕ → ℕ} {K : EpochUpdates T E} (st : K.Store) (p : Point) (fresh : p ∉ st.live) :
    (st.insert p).ret = (st.add p fresh).ret := by
  have no := fun h => fresh ((K.find_ok st.data p st.large).1.mp h)
  simp only [EpochUpdates.Store.insert, dite_eq_right no]

set_option maxHeartbeats 500000 in
theorem bootInsert_runs (ins : Inserts J S cp space step P)
    (s : Wide J S) (st : Resident (KernelStore M hp dir mon)) (p : Point)
    (heap : s.heap = owned ∪ frame) (d : owned.Disjoint frame)
    (ok : Resident.At J S cp s.heap r a st owned) (fresh : p ∉ st.model.live)
    (ptr : (s.base (K := 8)).reg (low J S (rNode 2)) = .ptr r) (hx : (s.base (K := 8)).reg (low J S (rX 2)) = .scalar p.1)
    (hy : (s.base (K := 8)).reg (low J S (rY 2)) = .scalar p.2) :
    let G := growth J S cp step
    ∃ t b, ∃ st' : Resident (KernelStore M hp dir mon), ∃ work, (bootInsert P).Runs s t work
      (bootSpace J S space * (1+st.model.history+1) + frame.keys.card) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ Resident.At J S cp t.heap r a st' b ∧
      st'.model = (st.model.insert p).ret ∧ st'.model.live = insert p st.model.live ∧
      st'.model.history = st.model.history + 1 ∧ Preserved a owned b ∧
      work + st'.credit G ≤ st.credit G + bootRate J S cp step * logBudget (st.model.history+1) := by
  let m := st.model
  let room := (Nat.succ_le_succ m.fits).trans m.room
  let v := (m.data.add p m.large room fresh).ret
  have asc : v.data.count = m.data.data.count + 1 := (m.data.add_ok p m.large room fresh mon).1
  obtain ⟨y, c, mid, localWork, run, out, dis, load, fields, test, localPay⟩ :=
    beforeGrowth_runs ins (s.base (K := 8)) st p heap d ok fresh ptr hx hy
  have first := Routine.bank_runs _ (s.extra (K := 8)) run
  rw [Store.extend_base] at first
  obtain ⟨t, b, final, work, tail, ht, db, active, keep, paid⟩ :=
    finishGrowth_runs ins m v asc y (s.extra (K := 8)) out dis load test
  have go := Routine.seq_runs (Reload.cursor _ 7) first tail
  have enough : growthSpace J S space ≤ bootSpace J S space := Nat.le_add_left ..
  have peak := Nat.add_le_add_right (Nat.mul_le_mul_right (1+m.history+1) enough) frame.keys.card
  let z := (m.add p fresh).ret
  have eq : z = (m.insert p).ret := (finish_add m p fresh).symm
  have hist : z.history = m.history + 1 := (m.add_ok p fresh).1
  have pts : z.live = insert p m.live := (m.add_ok p fresh).2.1
  have atZ : Active J S cp z.data z.history final t.heap r a b := by
    rw [hist]
    exact active
  let G := growth J S cp step
  obtain ⟨initial, before⟩ := opening_cover (J := J) (S := S) (cp := cp) (frame := frame) (owned := owned) (r := r) (a := a) st (heap ▸ ok) G
  have budget := FunctorEpoch.insert_runs D m.level initial
    (show localWork + 1 + (work+1) ≤ localWork + 2 + work by omega) localPay paid
  refine ⟨t, b, Resident.active z final, _, go.mono le_rfl (max_le le_rfl peak), ht, db,
    ⟨by rw [hist]; exact Nat.succ_pos _, atZ⟩, eq, pts, hist, fields.trans keep load.valid.mem, ?_⟩
  change _ + FunctorEpoch.credit G z.exponent z.history final ≤ _
  rw [z.level, hist, ← before]
  exact budget

end DCH.Unified.Bootstrap.Functor
