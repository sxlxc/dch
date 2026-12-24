module

public import DCH.Unified.Bootstrap.Functor.Lazy
import Mathlib.Tactic

/-! Match the dependent branch in EpochUpdates.finish. The instruction
for testing the edge is charged to the local insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {r a space step mid : ℕ} {owned frame : Rows 12}
  {dir : Primal.Stores.Directional hp} {mon : Monotone D} {P : Code J S}

def wideTest (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Comparison (Regs J S + 8) :=
  .equal (Fin.castAdd 8 (guard J S)) (Fin.castAdd 8 (saved J S 12))

def finishGrowth (P : Code J S) : WideCode J S :=
  .branch (wideTest J S) (rebuild P) (.skip _ _)

def Finished (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp : ℕ)
    (st : KernelStore M hp dir mon) (n amt : ℕ) (h : Rows 12) (r a : ℕ) (b : Rows 12) :=
  Active J S cp st.data n amt h r a b

set_option maxHeartbeats 500000 in
theorem finishGrowth_runs (ins : Inserts J S cp space step P) (st : KernelStore M hp dir mon)
    (v : Phase M hp st.exponent) (asc : v.data.count = st.data.data.count + 1)
    (s : Mem J S) (e : Fin 8 → Word) (heap : s.heap = owned ∪ frame) (d : owned.Disjoint frame)
    (load : Loaded J S cp v (st.history+1) mid s r a owned)
    (test : (edgeTest J S).target s = some (decide (st.history+1 = 2^(st.exponent+1)))) :
    let z := (EpochUpdates.finish st v asc).ret
    let G := growth J S cp step
    ∃ t b final work, (finishGrowth P).Runs (s.extend e) t (work+1)
      (growthSpace J S space * (1+st.history+1) + frame.keys.card) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧
      Finished (dir := dir) (mon := mon) J S cp z (st.history+1) final t.heap r a b ∧ Preserved a owned b ∧
      work + final + G * growthBank (epochIndex (st.history+1)) (st.history+1) ≤
        mid + G * growthBank st.exponent (st.history+1) := by
  have wide : (wideTest J S).target (s.extend e) =
      some (decide (st.history+1 = 2^(st.exponent+1))) := by
    simpa [edgeTest, wideTest, Comparison.target, Store.extend] using test
  have fits : v.data.count ≤ st.history+1 := asc ▸ Nat.succ_le_succ st.fits
  have cap : 2^st.exponent ≤ 2^256 + (st.history+1) :=
    (show 2^st.exponent ≤ 2^256 + st.history by rw [st.level]; exact epochIndex_space _).trans
      (Nat.add_le_add_left (Nat.le_succ _) _)
  have size : (s.extend e).size ≤ growthSpace J S space * (1+(st.history+1)) + frame.keys.card := by
    simp only [Store.size, Store.extend, heap, rows_union_card d, growthSpace]
    exact Nat.add_le_add_right ((load.valid.space cap fits).trans
      (Nat.mul_le_mul_right _ ((le_max_left ..).trans (Nat.le_succ _)))) _
  dsimp only
  rw [Nat.add_assoc 1 st.history]
  unfold EpochUpdates.finish
  dsimp only
  by_cases edge : st.history+1 = 2^(st.exponent+1)
  · simp only [dite_eq_left edge]
    unfold Finished
    dsimp only
    rw [decide_eq_true edge] at wide
    obtain ⟨t, b, final, work, run, out, sep, ok, keep, paid⟩ :=
      rebuild_runs mon ins st.large fits edge s e heap d load
    have go := Routine.branch_runs (Q := Routine.skip _ _) wide run
    exact ⟨t, b, final, work, go.mono le_rfl (max_le size le_rfl), out, sep, ok, keep,
      FunctorEpoch.finish_boundary st.large edge paid mid⟩
  · have inside := edge
    simp only [dite_eq_right inside]
    unfold Finished
    dsimp only
    rw [decide_eq_false inside] at wide
    have go := Routine.branch_runs (P := rebuild P) wide (Routine.skip_runs (s.extend e))
    exact ⟨s.extend e, owned, mid, 0, go.mono le_rfl (max_le size size), by simpa only [Store.extend] using heap, d, by simpa only [Store.extend] using load.valid,
      Preserved.refl a owned, FunctorEpoch.finish_regular st.level inside _ _⟩

end DCH.Unified.Bootstrap.Functor
