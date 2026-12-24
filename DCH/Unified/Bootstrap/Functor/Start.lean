module

public import DCH.Unified.Bootstrap.Functor.Parameters
import Mathlib.Tactic

/-! Cabinet constants for the lazy start and for each successive growth. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


def bankMap (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Fin 16 ↪ Fin (Regs J S) :=
  ⟨saved J S, fun _ _ e => Fin.ext (Nat.add_left_cancel
    (show 6 + _ = 6 + _ from congrArg Fin.val ((low J S).injective e)))⟩

def startEpoch (J : PhysJoinDelete M) (S : PhysSecondary hp X) (b : Bool) : Code J S :=
  .seq (guard J S) (RegisterMap.program (Counter.compute b) (bankMap J S)) (epochInit12 J S)

def startTime (j : ℕ) := 70 + 12 * (j+1) + 1 + (21 * rankCapacity j + 107)

theorem startTime_le (big : 256 ≤ j) : startTime j ≤ 35 * (j + 1) := by
  have := rankCapacity_le j big
  unfold startTime
  omega

theorem startEpoch_runs (cp : ℕ) (big : 256 ≤ j) {b : Bool} (s : Mem J S)
    {r a : ℕ} {owned frame : Rows 12} (heap : s.heap = owned ∪ frame)
    (sep : owned.Disjoint frame) (empty : EmptyAt s.heap r a owned)
    (hdr : s.reg (header J S) = .ptr a)
    (args : Counter.Given b (RegisterMap.gather (bankMap J S) s) j) :
    ∃ t z, (startEpoch J S b).Runs s t (startTime j) (s.size + rankCapacity j + 3) ∧
      t.heap = z ∪ frame ∧ z.Disjoint frame ∧
      Active J S cp (initial M hp j) 0 (seedBalance M S cp j) t.heap r a z ∧
      Preserved a owned z ∧
      t.reg (low J S (rNode 2)) = s.reg (low J S (rNode 2)) ∧
      t.reg (low J S (rX 2)) = s.reg (low J S (rX 2)) ∧
      t.reg (low J S (rY 2)) = s.reg (low J S (rY 2)) := by
  obtain ⟨w, run, hw, words⟩ := Counter.compute_runs _ args big
  obtain ⟨v, one, hv, inside, outside⟩ := PolyNavAlloc.regMap_emb_runs _ (bankMap J S) s run
  have eq : v.heap = s.heap := hv.trans hw
  have same : v.size = s.size := congrArg (fun f : Rows 12 => f.keys.card) eq
  have keep (i : Fin (Cabinet.R 2)) (h : i.val < 6) : v.reg (low J S i) = s.reg (low J S i) := by
    apply outside
    rintro ⟨k, e⟩
    have := congrArg Fin.val ((low J S).injective (show low J S (rBank 2 k) = _ from e))
    simp [rBank] at this
    omega
  obtain ⟨t, z, two, ht, df, ok, preserved, node, pointX, pointY⟩ :=
    epochInit12_runs cp big v (eq.trans heap) sep (eq.symm ▸ empty)
      ((keep _ (by decide)).trans hdr) (fun k => (inside k).trans (words k))
  exact ⟨t, z, (Routine.seq_runs (guard J S) one two).mono le_rfl
    (max_le (by change s.size ≤ _; omega) (by rw [same])), ht, df, ok, preserved,
    node.trans (keep _ (by decide)), pointX.trans (keep _ (by decide)), pointY.trans (keep _ (by decide))⟩

end DCH.Unified.Bootstrap.Functor
