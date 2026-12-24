module

public import DCH.Unified.Bootstrap.Functor.Finish
import Mathlib.Tactic

/-! The first insertion pays for the lazy start. Later insertions use
the same code, with the cabinet already allocated. -/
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

def bootSpace (J : PhysJoinDelete M) (S : PhysSecondary hp X) (space : ℕ) :=
  space * (2^256 + 3) + residentSpace J S + rankCapacity 256 + 4 + growthSpace J S space

def bootStep (step : ℕ) := step + ensureTime + (unspill 2).cost + 6

def beforeGrowth (P : Code J S) : Code J S :=
  .seq (guard J S) (ensure J S) (.seq (guard J S) P (inspectEpoch J S))

theorem step_space (level : j = epochIndex n) :
    space * (1+n+2^j) ≤ bootSpace J S space * (1+n) ∧
    space * (1+n+1+2^j) ≤ bootSpace J S space * (1+n+1) := by
  have cap : 2^j ≤ 2^256+n := level ▸ epochIndex_space _
  have bound (m : ℕ) (hm : n ≤ m) : space * (1+m+2^j) ≤ bootSpace J S space * (1+m) := by
    have sz : 1+m+2^j ≤ (2^256+3) * (1+m) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; omega
    exact (Nat.mul_le_mul_left space sz).trans (by rw [← Nat.mul_assoc]; apply Nat.mul_le_mul_right; unfold bootSpace; omega)
  exact ⟨bound n le_rfl, by rw [Nat.add_assoc 1 n]; exact bound _ (Nat.le_succ _)⟩

theorem beforeGrowth_runs (ins : Inserts J S cp space step P)
    (s : Mem J S) (st : Resident (KernelStore M hp dir mon)) (p : Point)
    (heap : s.heap = owned ∪ frame) (d : owned.Disjoint frame)
    (ok : Resident.At J S cp s.heap r a st owned) (fresh : p ∉ st.model.live)
    (ptr : s.reg (low J S (rNode 2)) = .ptr r) (hx : s.reg (low J S (rX 2)) = .scalar p.1)
    (hy : s.reg (low J S (rY 2)) = .scalar p.2) :
    let v := (st.model.data.add p st.model.large ((Nat.succ_le_succ st.model.fits).trans st.model.room) fresh).ret
    ∃ t b mid work, (beforeGrowth P).Runs s t work
      (bootSpace J S space * (1+st.model.history+1) + frame.keys.card) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧
      Loaded J S cp v (st.model.history+1) mid t r a b ∧ Preserved a owned b ∧
      (edgeTest J S).target t = some (decide (st.model.history+1 = 2^(st.model.exponent+1))) ∧
      work + 2 + mid ≤ opening S cp st + bootStep step * (st.model.exponent+1) := by
  obtain ⟨v, z, first, hv, sep, init, keep, node, left, right⟩ := ensure_runs s st heap d ok ptr
  obtain ⟨y, b, mid, work, add, out, df, active, fields, reg, paid⟩ :=
    ins st.model.data p st.model.large ((Nat.succ_le_succ st.model.fits).trans st.model.room)
      fresh v hv sep init st.model.fits node (left.trans hx) (right.trans hy)
  obtain ⟨t, read, ht, load, edge⟩ := inspectEpoch_runs y out active reg
  have go := Routine.seq_runs (guard J S) first (Routine.seq_runs (guard J S) add read)
  have start : s.size + rankCapacity 256 + 3 ≤
      bootSpace J S space * (1 + st.model.history + 1) + frame.keys.card := by
    have rows := ok.space
    have ge : residentSpace J S + rankCapacity 256 + 3 ≤ bootSpace J S space := by
      unfold bootSpace; omega
    have le := Nat.mul_le_mul_right (1+st.model.history+1) ge
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add (residentSpace J S), Nat.mul_add (rankCapacity 256)] at le
    rw [Store.size, heap, rows_union_card d]
    omega
  have bound := (step_space (J := J) (S := S) (space := space) st.model.level).2
  have pk := Nat.add_le_add_right bound frame.keys.card
  refine ⟨t, b, mid, _, go.mono le_rfl (max_le start (max_le pk (add.output_size.trans pk))),
    ht.trans out, df, load, keep.trans fields init.mem, edge, ?_⟩
  rw [bootStep, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add ensureTime,
    Nat.mul_add (unspill 2).cost]
  omega

end DCH.Unified.Bootstrap.Functor
