module

public import DCH.Unified.Bootstrap.Functor.Restart
public import DCH.Unified.Bootstrap.Functor.Stamp
import Mathlib.Tactic

/-! The same fixed-level insertion program is used for normal updates
and for the fold in the growth loop. Its space bound uses the exponent
even during a reload with very few surviving points. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


def Inserts (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp space step : ℕ) (P : Code J S) :=
  ∀ {j : ℕ} (u : Phase M hp j) (p : Point) (big : 256 ≤ j)
    (room : u.data.count + 1 ≤ 2^(j+1)) (fresh : p ∉ u.data.live)
    (s : Mem J S) {owned frame : Rows 12} {n amount r a : ℕ},
    s.heap = owned ∪ frame → owned.Disjoint frame →
    Active J S cp u n amount s.heap r a owned → u.data.count ≤ n →
    s.reg (low J S (rNode 2)) = .ptr r → s.reg (low J S (rX 2)) = .scalar p.1 →
    s.reg (low J S (rY 2)) = .scalar p.2 →
    ∃ t b balance work,
      P.Runs s t work (space * (1 + n + 1 + 2^j) + frame.keys.card) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧
      Active J S cp (u.add p big room fresh).ret (n+1) balance t.heap r a b ∧
      Preserved a owned b ∧ t.reg (low J S (rNode 2)) = .ptr r ∧
      work + balance ≤ amount + step * (j + 1)

def Erases (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp space step : ℕ) (P : Code J S) :=
  ∀ {j : ℕ} (u : Phase M hp j) (p : Point) (big : 256 ≤ j) (live : p ∈ u.data.live)
    (s : Mem J S) {owned frame : Rows 12} {n amount r a : ℕ},
    s.heap = owned ∪ frame → owned.Disjoint frame →
    Active J S cp u n amount s.heap r a owned → u.data.count ≤ n →
    s.reg (low J S (rNode 2)) = .ptr r → s.reg (low J S (rX 2)) = .scalar p.1 →
    s.reg (low J S (rY 2)) = .scalar p.2 →
    ∃ t b balance work,
      P.Runs s t work (space * (1 + n + 2^j) + frame.keys.card) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧
      Active J S cp (u.erase p big live).ret n balance t.heap r a b ∧ Preserved a owned b ∧
      work + balance ≤ amount + step * ((j+1) + (D (j^4))^2)

def reloadSpace (J : PhysJoinDelete M) (S : PhysSecondary hp X) (space : ℕ) :=
  3 * space + 2 * residentSpace J S + 10

abbrev ports (J : PhysJoinDelete M) (S : PhysSecondary hp X) : 3 ≤ Regs J S :=
  (by decide : 3 ≤ 9).trans (width J S)

abbrev updates (M : PhysMerger) (hp : Parametric.Heap V D) (mon : Monotone D) :=
  Tagged.updates M.toMergerSpec hp.toVerticalHeap mon

variable {space step n r a : ℕ} {P : Code J S} {frame old : Rows 12}

theorem reload_step (mon : Monotone D) (ins : Inserts J S cp space step P)
    (big : 256 ≤ j) (edge : n = 2^j) :
    Reload.Step (ports J S) P (updates M hp mon) big r
      (reloadSpace J S space * (1+n) + frame.keys.card) (step * (j+1))
      (After J S cp r a old frame) := by
  rintro q p fresh room s credit ⟨owned, heap, d, ok, kept⟩ ptr hx hy
  obtain ⟨t, b, bal, work, run, out, dis, next, keep, _, paid⟩ :=
    ins q p big room fresh s heap d ok le_rfl ptr hx hy
  have cap : q.data.count + 1 ≤ 2^(j+1) := room
  rw [pow_succ, ← edge] at cap
  have bound : 1 + q.data.count + 1 + 2^j ≤ 3 * (1+n) := by omega
  have mid := Nat.mul_le_mul_left space bound
  rw [← Nat.mul_assoc, Nat.mul_comm space 3] at mid
  have cost := mid.trans (Nat.mul_le_mul_right _ (show 3*space ≤ reloadSpace J S space by
    unfold reloadSpace; omega))
  refine ⟨t, bal, work, run.mono le_rfl (Nat.add_le_add_right cost _),
    ⟨b, out, dis, ?_, kept.trans keep ok.mem⟩, paid⟩
  change Active J S cp (q.add p big room fresh).ret (q.add p big room fresh).ret.data.count bal t.heap r a b
  rw [(q.add_ok p big room fresh mon).1]
  exact next

theorem reload_frame (link : Attached frame r a) {scan : Rows 12} (sep : scan.Disjoint frame)
    (edge : n = 2^j) :
    Reload.Framed (After (j := j) J S cp r a old (scan ∪ frame))
      (After J S cp r a old frame) scan
      (reloadSpace J S space * (1+n) + (scan ∪ frame).keys.card) := by
  apply after_framed link sep edge
  rw [rows_union_card sep]
  apply Nat.add_le_add_right
  have cap := Nat.mul_le_mul_left (residentSpace J S) (show 1 + 2*n ≤ 2 * (1+n) by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2] at cap
  exact cap.trans (Nat.mul_le_mul_right _ (by unfold reloadSpace; omega))

theorem reload_price {price price' xs before final work}
    (h : FunctorEpoch.Reload price xs before final work) (le : price ≤ price') :
    FunctorEpoch.Reload price' xs before final work := by
  induction h with
  | nil => exact .nil _
  | cons p one _ tail => exact .cons p (by omega) tail

end DCH.Unified.Bootstrap.Functor
