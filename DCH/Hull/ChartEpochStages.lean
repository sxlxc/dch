module

public import DCH.Hull.ChartEpochRoll
public import DCH.Hull.ChartEpochSimulation
import Mathlib.Tactic

/-! Fixed epoch calls operate on a single exponent. They expose their
owned heap, preserve a disjoint frame, and keep both the query layer
and the private representation. The additional rebuilding allowance
pays for physical work per reinserted point. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Cslib.Algorithms.Lean Kinetic
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ}

abbrev View (S : ℕ → Type) := {j : ℕ} → S j → Rows 4 → Word → Prop

structure Stages (S : ℕ → Type) (K : ℕ) where
  root : Fin K
  add : Routine (9+K) 6
  erase : Routine (9+K) 6
  rebuild : Routine (9+K) 6
  privateState : {j : ℕ} → S j → ℕ → Store K 6 → Prop
  multiplier : ℕ
  slack : ℕ
  load : ℕ
  cells : ℕ

structure Ready (A : View S) (P : Stages S K) {j : ℕ} (a : S j)
    (cr : ℕ) (m : Store K 6) : Prop where
  private_ : P.privateState a cr m
  closed : Closed (Arena.project m.heap) (m.reg P.root)
  query : A a (Arena.project m.heap) (m.reg P.root)

def loadSize (j : ℕ) := 2^(j+1)*(j+1+1)+2^j+2^(j+1)+1

def Stages.room (P : Stages S K) (j : ℕ) := P.cells*(1+2^(j+1))

/-- Both routines for a point update and the rebuild can employ
amortized overhead credit, supplied by the physical representation. -/
def Stages.Call (P : Stages S K) (A : View S)
    (routine : Routine (9+K) 6) (j cr : ℕ) (s : Memory K 6)
    (frame : Rows 6) {k : ℕ} (next : TimeM ℕ (S k)) (overhead : ℕ)
    (post : Rows 6 → Memory K 6 → Prop) : Prop :=
  ∃ t owned' cr' work, routine.Runs s t work (P.room j+frame.keys.card) ∧
    t.heap=owned' ∪ frame ∧ owned'.Disjoint frame ∧
    Ready A P next.ret cr' ⟨t.extra,owned'⟩ ∧
    work+cr' ≤ cr+P.multiplier*next.time+overhead ∧ post owned' t

structure Fixed (U : EpochUpdates S E) (A : View S) (P : Stages S K) : Prop where
  initial : P.privateState (U.init 256).ret 0 ⟨fun _ => .nil,∅⟩
  size : ∀ {j} {a : S j} {cr m}, 256≤j → U.count a≤2^(j+1) →
    Ready A P a cr m → m.size≤P.room j
  insert : ∀ {j} {a : S j} {cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → Ready A P a cr ⟨s.extra,owned⟩ →
    ∀ p big room fresh, Argument s p →
    P.Call A P.add j cr s frame (U.add a p big room fresh) (P.slack*(j+1))
      (fun _ _ => True)
  remove : ∀ {j} {a : S j} {cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → Ready A P a cr ⟨s.extra,owned⟩ →
    ∀ n, U.count a≤n → n<2^(j+1) → ∀ p big live, Argument s p →
    P.Call A P.erase j cr s frame (U.erase a p big live) (P.slack*(j+1))
      (fun h t => 2*((U.lines a).erase p).card≤n → Retire h t ((U.lines a).erase p))
  rebuild : ∀ {j} {a : S j} {cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → Ready A P a cr ⟨s.extra,owned⟩ →
    ∀ big enough, P.Call A P.rebuild j cr s frame
      (U.rebuild a big (2^(j+1)) enough rfl) (P.load*loadSize j) (fun _ _ => True)

/-- Agreement of the functional heap and query layer with its fixed
epoch implementation. Repricing can change the deletion factor. -/
structure Agreement (U : EpochUpdates S E) (A : View S)
    {hp : Parametric.Heap U.Store logBudget} (X : Index hp) : Prop where
  empty : hp.empty=EpochUpdates.Store.empty U
  sound : ∀ {a B n}, hp.rep a B n → a.live=B ∧ a.history=n
  query : ∀ a B h r, X.At h r a B ↔ A a.data h r
  insert : hp.insert=EpochUpdates.Store.insert
  delete : hp.delete=EpochUpdates.Store.delete

namespace Stages

variable (P : Stages S K)

def bank (j n : ℕ) := P.load*(8*growthBank j n)

def engine (U : EpochUpdates S E) : Engine U.Store (K+2) where
  root := Fin.castAdd 2 P.root
  add := Boundary.roll P.add P.rebuild
  erase := linkedEdit P.erase
  privateState a _ _ cr m := Boundary.Clock m.extra a.history a.exponent ∧
    ∃ x, P.privateState a.data x m.base ∧ cr=x+P.bank a.exponent a.history
  multiplier := P.multiplier
  slack := (P.slack+P.load*8)*257+12
  cells := P.cells*(3+2^256*2)

end Stages
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
