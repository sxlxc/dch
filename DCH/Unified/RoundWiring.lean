module

public import DCH.Unified.JoinDelete.Impl
public import DCH.Unified.Outer.GlobalRebuild

/-! Apply the same physical bootstrap twice, then use global rebuilding
to obtain bounds in terms of the live hull size. -/

@[expose] public section
noncomputable section
namespace DCH.Unified
open Parametric Primal.Physical
open Parametric.Outer.Catalog (Tagged)

namespace RoundWiring

/-- Reuse the resident, its routines and its credit. The extra unit in the
multiplier pays for the logarithmic term even when `k = 0`. -/
def PhysSecondary.reprice {V : Type} {D F : ℕ → ℕ} {hp : Parametric.Heap V D}
    {X : ChartIndex.Index hp} (S : PhysSecondary hp X) (k : ℕ)
    (bound : ∀ n, D n ≤ k * F n) :
    PhysSecondary (hp.reprice k bound) (ChartIndex.reprice X k bound) :=
  have rate_le : S.rate ≤ S.rate * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  { S with
    rate := S.rate * (k + 1)
    create_runs := by
      intro s frame r row heap rd ptr
      obtain ⟨t, a, owned, work, run, eq, dis, rep, hdr, reg, paid⟩ :=
        S.create_runs s frame r row heap rd ptr
      exact ⟨t, a, owned, work, run, eq, dis, rep, hdr, reg, paid.trans rate_le⟩
    insert_runs := by
      intro s owned frame r a st p heap dis rep fresh ptr x y
      obtain ⟨t, rows, st', work, run, eq, sep, ok, model, pts, hist, hdr, paid⟩ :=
        S.insert_runs s owned frame r a st p heap dis rep fresh ptr x y
      exact ⟨t, rows, st', work, run, eq, sep, ok, model, pts, hist, hdr,
        paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rate_le) _)⟩
    delete_runs := by
      intro s owned frame r a st p heap dis rep live ptr x y
      obtain ⟨t, rows, st', work, run, eq, sep, ok, model, pts, hist, hdr, paid⟩ :=
        S.delete_runs s owned frame r a st p heap dis rep live ptr x y
      refine ⟨t, rows, st', work, run, eq, sep, ok, model, pts, hist, hdr,
        paid.trans (Nat.add_le_add_left ?_ _)⟩
      rw [Nat.mul_assoc, Nat.mul_add (k + 1)]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        ((bound _).trans (Nat.mul_le_mul_right _ (Nat.le_succ k)))
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) }

end RoundWiring

namespace PhysSecondary
export RoundWiring.PhysSecondary (reprice)
end PhysSecondary

namespace RoundWiring

/-- One physical round, polymorphic in the source heap and its raw query index.
The directory reaches that index through the resident's bridge header. -/
abbrev BootstrapStep (M : PhysMerger) :=
  ∀ {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}
    (dir : Primal.Stores.Directional hp) (mon : Monotone D),
    PhysSecondary hp X →
    PhysSecondary ((Tagged.kernel M.toMergerSpec hp dir mon).heap mon)
      (ChartIndex.round M.toMergerSpec (derefIndex X) dir mon)

/-- The join-delete implementation is a parameter of the bootstrap construction.
Its public input and output types depend only on the merger. -/
abbrev BootstrapFn (M : PhysMerger) (_J : PhysJoinDelete M) := BootstrapStep M

theorem base_mono : Monotone (fun n => n * logBudget n) :=
  fun _ _ le => Nat.mul_le_mul le (Rebuild.logBudget_mono le)

variable (M : PhysMerger)

def round1Index :=
  ChartIndex.round M.toMergerSpec (derefIndex Outer.mutableBaseRaw)
    baseVertical_directional base_mono

def round1Secondary (boot : BootstrapStep M) :
    PhysSecondary _ (round1Index M) :=
  boot baseVertical_directional base_mono Outer.baseSecondary

theorem dir1 : Primal.Stores.Directional
    ((Tagged.kernel M.toMergerSpec baseHeap baseVertical_directional base_mono).heap base_mono) :=
  (Tagged.kernel M.toMergerSpec baseHeap baseVertical_directional base_mono).directional base_mono

def round2Index :=
  ChartIndex.round M.toMergerSpec (derefIndex (round1Index M)) (dir1 M) (boost_mono base_mono)

def round2Secondary (boot : BootstrapStep M) :
    PhysSecondary _ (round2Index M) :=
  boot (dir1 M) (boost_mono base_mono) (round1Secondary M boot)

abbrev hpFinal := OptimalHull.heap M.toMergerSpec

theorem dirFinal : Primal.Stores.Directional (hpFinal M) :=
  (optimalHeap M.toMergerSpec).2.2

/-- The two physical rounds use a bridge header at each level. Their heap
and final price agree definitionally with the functional two-round heap. -/
def XFinal : ChartIndex.Index (hpFinal M) :=
  let price := second_round_bound first_round_bound.choose_spec
  ChartIndex.reprice (round2Index M) price.choose price.choose_spec

def finalSecondary (boot : BootstrapStep M) :
    PhysSecondary (hpFinal M) (XFinal M) :=
  let price := second_round_bound first_round_bound.choose_spec
  (round2Secondary M boot).reprice price.choose price.choose_spec

theorem fullyDynamicHull_of_unified
    (boot : BootstrapFn M (JoinDelete.physJoinDelete M)) : HullProgram.ExistsWithBounds :=
  Outer.realizes_of_secondary (dirFinal M) (finalSecondary M boot)

end RoundWiring
end DCH.Unified
