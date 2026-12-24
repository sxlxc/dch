module

public import DCH.Hull.ChartQueryRound
public import DCH.Hull.ChartMutableIndex
import Mathlib.Tactic

/-! Iterate the physical query compiler on the same two tagged epochs and
the same insertion history used by the functional dynamic heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex
open PointerMachine IntervalTree Parametric Kinetic
open Outer.Catalog
open scoped Classical

variable {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D}
  {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ}

def roundPrice (p f : ℕ) := 257 * (35 + (p+81)*(40*(36*f+13)) + 9*p)

private theorem vertical_cost {j n} (p f) (big : 256 ≤ j) (level : j+1 ≤ 257*logBudget n) :
    let T := 40*((36*f+13)*j)
    35+(p+2+79)*T ≤ roundPrice p f * logBudget n ∧
    T + p * logBudget (j^4) ≤ roundPrice p f * logBudget n := by
  have log := (epoch_logs (n:=0) big (Nat.zero_le _)).2.2.2
  have small : degreeLog j ≤ j := (Nat.sub_le ..).trans (Nat.log_le_self ..)
  have cap := Nat.mul_le_mul_left p (log.trans (Nat.mul_le_mul_left 9 small))
  have bound := Nat.mul_le_mul_left (35 + (p+81)*(40*(36*f+13)) + 9*p) level
  dsimp only [roundPrice]
  constructor <;> nlinarith only [cap,bound,Nat.zero_le p,Nat.zero_le j,Nat.zero_le f,
    Nat.zero_le (p*j),Nat.zero_le (p*f),Nat.zero_le (j*f),Nat.zero_le (p*f*j)]

private theorem contact_cost (p f t : ℕ) :
    20+(p+2+68)*t ≤ roundPrice p f * (t+1) := by
  have le : p+70 ≤ roundPrice p f := by
    unfold roundPrice
    omega
  nlinarith only [le,Nat.mul_le_mul_right t le,Nat.zero_le p]

/-- The root directory of a tagged heap is determined by the live epoch.
In particular the recursive queries do not inspect the ticket dictionary,
edit buffers, counters, or other state used only for updates. -/
def round (hs : Merger.Spec ops rep φ C) (X : Index hp)
    (dir : Stores.Directional hp) (mon : Monotone D) :
    Index ((Tagged.kernel hs hp dir mon).heap mon) where
  kv := 12+X.kv
  kc := 13+X.kc
  vertical := vertical X
  contact := contact X
  price := roundPrice X.price hp.factor
  positive := Nat.zero_lt_succ _
  At h root a _ := Layer X a.exponent a.data.data.idx a.data.book.tag h root
  mono := fun ok keep => Layer.mono ok keep
  vertical_runs := by
    rintro a B n s q ⟨rfl,rfl⟩ ok num den
    obtain ⟨t,b,go,rest⟩ := vertical_epoch X dir (a.data.data.queries a.large) q s ok num den
    have level := (congrArg (·+1) a.level).le.trans (epochIndex_log _)
    obtain ⟨clock,stack⟩ := vertical_cost X.price hp.factor a.large level
    exact ⟨t,b,go.mono clock ((Nat.add_assoc ..).le.trans (Nat.add_le_add_left stack _)),rest⟩
  contact_runs := by
    intro a B n s q _ ok x y
    obtain ⟨t,go,rest⟩ := contact_epoch X q s ok x y
    exact ⟨t,go.mono (contact_cost X.price hp.factor _) le_rfl,rest⟩

/-- Changing the asymptotic deletion budget is proof-only. -/
def reprice (X : Index hp) {F : ℕ → ℕ} (k : ℕ) (bound : ∀ n, D n ≤ k*F n) :
    Index (hp.reprice k bound) where
  kv := X.kv
  kc := X.kc
  vertical := X.vertical
  contact := X.contact
  price := X.price
  positive := Nat.mul_pos (Nat.succ_pos _) X.positive
  At := X.At
  mono := X.mono
  vertical_runs := X.vertical_runs
  contact_runs := X.contact_runs

/-- Two applications of Theorem 8 compile into fixed pointer routines.
The register counts are independent of the live and historical sizes. -/
def optimal (hs : Merger.Spec ops rep φ C) : Index (OptimalHull.heap hs) :=
  let mono : Monotone (fun n => n*logBudget n) :=
    fun _ _ le => Nat.mul_le_mul le (Rebuild.logBudget_mono le)
  let first := round hs mutableBase baseVertical_directional mono
  let second := round hs first ((Tagged.kernel hs baseHeap baseVertical_directional mono).directional mono) (boost_mono mono)
  let price := second_round_bound first_round_bound.choose_spec
  reprice second price.choose price.choose_spec

end DCH.Primal.Physical.ChartIndex
