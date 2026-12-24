module

public import DCH.Unified.Bootstrap.Functor.Refill
import Mathlib.Tactic

/-! The doubling branch, with a common high-water bound for the old
epoch, the scan arena, the newly initialized epoch and its reload. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open Reload (cursor)
variable {space step n r a : ℕ} {P : Code J S} {owned frame : Rows 12}

def rebuild (P : Code J S) : WideCode J S :=
  .seq (cursor _ 7) (restart J S) (refill P)

def growth (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp step : ℕ) :=
  FunctorEpoch.growthRate (step + 11) (seedRate M S cp) (clearCost J S) (residentSpace J S) 35 40

def growthSpace (J : PhysJoinDelete M) (S : PhysSecondary hp X) (space : ℕ) :=
  max (residentSpace J S) (reloadSpace J S space) + 1

theorem doubling_peak {size len frame : ℕ} (big : 256 ≤ j) (edge : n = 2^(j+1)) (length : len ≤ n)
    (old : size ≤ residentSpace J S * (1+n) + frame) :
    max (setupPeak size len frame j) (reloadSpace J S space * (1+n) + (len+frame)) ≤
      growthSpace J S space * (1+n) + frame := by
  have lev : j + 1 < n := edge.symm ▸ Nat.lt_two_pow_self
  have cap := rankCapacity_le (j+1) (big.trans (Nat.le_succ _))
  have budget := Nat.mul_le_mul_right (1+n) (show 10 ≤ reloadSpace J S space by unfold reloadSpace; omega)
  rw [setupPeak, max_assoc]
  exact FunctorEpoch.rebuild_peak (newRate := reloadSpace J S space) old length le_rfl
    (max_le (by omega) le_rfl)

theorem rebuild_runs (mon : Monotone D) (ins : Inserts J S cp space step P)
    (big : 256 ≤ j) (fits : u.data.count ≤ n) (edge : n = 2^(j+1))
    (s : Mem J S) (e : Fin 8 → Word) (heap : s.heap = owned ∪ frame)
    (dis : owned.Disjoint frame) (load : Loaded J S cp u n amount s r a owned) :
    let z := (updates M hp mon).rebuild u big n fits edge
    let G := growth J S cp step
    ∃ t b final work, (rebuild P).Runs (s.extend e) t work
      (growthSpace J S space * (1+n) + frame.keys.card) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ Active J S cp z.ret n final t.heap r a b ∧
      Preserved a owned b ∧ work + final + G * growthBank (j+1) n ≤ G * growthBank j n := by
  obtain ⟨v, scan, sweep, first, ready, cost⟩ := restart_runs s e heap dis load big
  obtain ⟨t, b, final, work, second, out, df, active, keep, paid⟩ :=
    refill_runs mon ins big fits edge (load.valid.node heap) v ready
  have go := Routine.seq_runs (cursor _ 7) first second
  have len : u.data.scan.ret.length ≤ u.data.count := ((updates M hp mon).scan_ok u big).2.2.1
  have cap : 2^j ≤ n := by rw [edge, pow_succ]; omega
  have rows := load.valid.space (cap.trans (Nat.le_add_left ..)) fits
  have size : s.size ≤ residentSpace J S * (1+n) + frame.keys.card := by
    rw [Store.size, heap, rows_union_card dis]
    exact Nat.add_le_add_right rows _
  have level : j+1 < n := edge.symm ▸ Nat.lt_two_pow_self
  have setup := startTime_le (j := j+1) (big.trans (Nat.le_succ _))
  refine ⟨t, b, final, _, go.mono le_rfl (doubling_peak big edge (len.trans fits) size),
    out, df, active, keep, ?_⟩
  exact FunctorEpoch.rebuild_paid (scan := 21*u.data.scan.ret.length + 8)
    (setup := startTime (j+1)) (aux := 4*u.data.scan.ret.length + 30)
    big edge fits len rows (by omega) (by omega) cost (by omega) (by omega)
    (seed_paid M S cp (j+1)) paid

end DCH.Unified.Bootstrap.Functor
