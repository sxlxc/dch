module

public import DCH.Unified.Bootstrap.Functor.Repack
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


def epochStep (P : Code J S) (inc : ℕ) : Code J S :=
  .seq (guard J S) (loadBank J S) (.seq (guard J S) P (saveBank J S inc))

def DataUpdate (P : Code J S) (cp : ℕ) (u v : Phase M hp j) (p : Point) (peak price : ℕ) : Prop :=
  ∀ (x : Image S j) (s : Mem J S) {amount : ℕ} {frame : Rows 12},
    Valid J cp u x amount → s.heap = x.data ∪ frame → x.data.Disjoint frame →
    (∀ k, s.reg (saved J S k) = x.bank k) →
    s.reg (low J S (rX 2)) = .scalar p.1 → s.reg (low J S (rY 2)) = .scalar p.2 →
    ∃ t, ∃ y : Image S j, ∃ balance work, P.Runs s t work (peak + frame.keys.card) ∧
      t.heap = y.data ∪ frame ∧ y.data.Disjoint frame ∧ Valid J cp v y balance ∧
      (∀ k, t.reg (saved J S k) = y.bank k) ∧ t.reg (header J S) = s.reg (header J S) ∧
      t.reg (low J S (rNode 2)) = s.reg (low J S (rNode 2)) ∧ work + balance ≤ amount + price

def stepOverhead := (unspill 2).cost + 84

variable {P : Code J S} {peak price n r a : ℕ} {frame owned : Rows 12} {v : Phase M hp j} {p : Point}

theorem epochStep_runs (inc : ℕ) (upd : DataUpdate P cp u v p peak price) (s : Mem J S)
    (heap : s.heap = owned ∪ frame) (dis : owned.Disjoint frame)
    (active : Active J S cp u n amount s.heap r a owned)
    (ptr : s.reg (low J S (rNode 2)) = .ptr r)
    (hx : s.reg (low J S (rX 2)) = .scalar p.1) (hy : s.reg (low J S (rY 2)) = .scalar p.2) :
    ∃ t b balance work,
      (epochStep P inc).Runs s t work (peak + 5 + frame.keys.card) ∧ t.heap = b ∪ frame ∧
      b.Disjoint frame ∧ Active J S cp v (n+inc) balance t.heap r a b ∧
      Preserved a owned b ∧ t.reg (low J S (rNode 2)) = .ptr r ∧
      work + balance ≤ amount + price + stepOverhead := by
  obtain ⟨w, read, same, loaded, xp, yp⟩ := readBank_runs s heap active ptr
  obtain ⟨x, cab, ids, row, pack, eq, miss, hist, args⟩ := loaded.values
  obtain ⟨start, sep, cf, absent, size⟩ := open_data pack (same.trans heap) dis eq miss
  obtain ⟨z, y, bal, work, body, hz, dz, valid, bank, addr, node, paid⟩ :=
    upd x w pack.toValid start sep args (xp.trans hx) (yp.trans hy)
  have spare : Spare row := by
    obtain ⟨_, _, v, _, split, _, _, free, _⟩ := active
    have h := congrArg (Finmap.lookup a) (eq.symm.trans split)
    rw [Finmap.lookup_insert, Finmap.lookup_insert] at h
    exact (Option.some.inj h).symm ▸ free
  obtain ⟨t, b, save, final, apart, ok, keep, pin⟩ := save_active (owned := owned) inc z valid hz dz cf
    (addr.trans loaded.hdr) (node.trans loaded.node) bank pack.chain pack.footprint pack.distinct
    hist spare absent (active.node heap) (by rw [eq, Finmap.lookup_insert])
  have go := Routine.seq_runs (guard J S) read (Routine.seq_runs (guard J S) body save)
  have before : s.size = w.size := congrArg (fun f : Rows 12 => f.keys.card) same.symm
  have pre := body.input_size
  have post := body.output_size
  refine ⟨t, b, bal, _, go.mono le_rfl ?_, final, apart, ok, keep, pin, ?_⟩
  · omega
  · unfold stepOverhead; omega

def dataSpace (space : ℕ) := space + 5
def dataRate (price : ℕ) := price + stepOverhead

theorem space_allowance {k : ℕ} (hk : 1 ≤ k) (space : ℕ) :
    space * k + 5 ≤ dataSpace space * k := by unfold dataSpace; rw [Nat.add_mul]; omega

theorem time_allowance {k : ℕ} (hk : 1 ≤ k) (price : ℕ) :
    price * k + stepOverhead ≤ dataRate price * k := by
  unfold dataRate
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hk) _

theorem insert_lift {space step : ℕ}
    (body : ∀ {j : ℕ} (u : Phase M hp j) (p : Point) (big : 256 ≤ j)
      (room : u.data.count + 1 ≤ 2^(j+1)) (fresh : p ∉ u.data.live),
      DataUpdate P cp u (u.add p big room fresh).ret p
        (space * (1 + u.data.count + 1 + 2^j)) (step * (j+1))) :
    Inserts J S cp (dataSpace space) (dataRate step) (epochStep P 1) := by
  intro j u p big room fresh s owned frame n amount r a heap dis active count ptr hx hy
  obtain ⟨t, b, bal, work, run, out, sep, ok, keep, node, paid⟩ :=
    epochStep_runs 1 (body u p big room fresh) s heap dis active ptr hx hy
  refine ⟨t, b, bal, work, run.mono le_rfl (Nat.add_le_add_right ?_ _), out, sep, ok, keep, node, ?_⟩
  · exact (space_allowance (by have h : 0 < 2^j := pow_pos (by decide) _; omega) space).trans (Nat.mul_le_mul_left _ (by omega))
  · have := time_allowance (show 1 ≤ j+1 by omega) step; omega

theorem erase_lift {space step : ℕ}
    (body : ∀ {j : ℕ} (u : Phase M hp j) (p : Point) (big : 256 ≤ j) (live : p ∈ u.data.live),
      DataUpdate P cp u (u.erase p big live).ret p
        (space * (1 + u.data.count + 2^j)) (step * ((j+1) + (D (j^4))^2))) :
    Erases J S cp (dataSpace space) (dataRate step) (epochStep P 0) := by
  intro j u p big live s owned frame n amount r a heap dis active count ptr hx hy
  obtain ⟨t, b, bal, work, run, out, sep, ok, keep, _, paid⟩ :=
    epochStep_runs 0 (body u p big live) s heap dis active ptr hx hy
  refine ⟨t, b, bal, work, run.mono le_rfl (Nat.add_le_add_right ?_ _), out, sep, ok, keep, ?_⟩
  · exact (space_allowance (by have h : 0 < 2^j := pow_pos (by decide) _; omega) space).trans (Nat.mul_le_mul_left _ (by omega))
  · have := time_allowance (show 1 ≤ j+1 + (D (j^4))^2 by omega) step; omega

end DCH.Unified.Bootstrap.Functor
