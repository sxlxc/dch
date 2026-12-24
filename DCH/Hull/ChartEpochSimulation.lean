module

public import DCH.Hull.ChartEpochPublish
import Mathlib.Tactic

/-! Simulation interface for one historical heap. The two mutation
routines return the exact functional successors. Each receives the
functional operation's own time allowance and a logarithmic allowance
for maintaining the physical representation. Extra credit belongs to
the implementation and is independent of the heap potential. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Cslib.Algorithms.Lean
open scoped Classical

variable {K : ℕ} {H : Type} {hp : Parametric.Heap H logBudget} {X : Index hp}

structure Engine (H : Type) (K : ℕ) where
  root : Fin K
  add : Routine (9+K) 6
  erase : Routine (9+K) 6
  privateState : H → Finset Point → ℕ → ℕ → Store K 6 → Prop
  multiplier : ℕ
  slack : ℕ
  cells : ℕ

/-- Only the owned subheap is visible to the representation, including
the closure proof for all pointers of the projected query layer. -/
structure Linked (X : Index hp) (P : Engine H K) (a : H) (B : Finset Point)
    (n extra : ℕ) (m : Store K 6) : Prop where
  private_ : P.privateState a B n extra m
  closed : Closed (Arena.project m.heap) (m.reg P.root)
  index : X.At (Arena.project m.heap) (m.reg P.root) a B

def Engine.peak (P : Engine H K) (hp : Parametric.Heap H logBudget) (a : H) (n : ℕ) :=
  P.cells*(1+n+hp.space a)

/-- One framed execution. Arbitrary prior values in the public ports
are allowed apart from the two coordinates of the supplied point.
The returned heap contains the original disjoint frame literally. -/
def Engine.Realizes (P : Engine H K) (X : Index hp)
    (routine : Routine (9+K) 6) (a : H) (n extra : ℕ) (s : Memory K 6)
    (frame : Rows 6) (next : TimeM ℕ H) (B' : Finset Point) (n' : ℕ)
    (post : Rows 6 → Memory K 6 → Prop) : Prop :=
  ∃ t owned' extra' work,
    routine.Runs s t work (P.peak hp a n+frame.keys.card) ∧
    t.heap=owned' ∪ frame ∧ owned'.Disjoint frame ∧
    Linked X P next.ret B' n' extra' ⟨t.extra,owned'⟩ ∧
    work+extra' ≤ extra+P.multiplier*next.time+P.slack*logBudget n ∧ post owned' t

structure Updates (X : Index hp) (P : Engine H K) : Prop where
  initial : P.privateState hp.empty ∅ 0 0 ⟨fun _ => .nil,∅⟩
  size : ∀ {a B n extra m},hp.rep a B n → Linked X P a B n extra m → m.size≤P.peak hp a n
  insert : ∀ {a B n extra} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → hp.rep a B n →
    Linked X P a B n extra ⟨s.extra,owned⟩ →
    ∀p,p∉B → Argument s p →
    P.Realizes X P.add a n extra s frame (hp.insert a p) (Insert.insert p B) (n+1)
      (fun _ _ => True)
  remove : ∀ {a B n extra} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → hp.rep a B n →
    Linked X P a B n extra ⟨s.extra,owned⟩ →
    ∀p,p∈B → Argument s p →
    P.Realizes X P.erase a n extra s frame (hp.delete a p) (B.erase p) n
      (fun h t => 2*(B.erase p).card≤n → Retire h t (B.erase p))

structure Simulation (X : Index hp) (K : ℕ) where
  program : Engine H K
  updates : Updates X program
  empty : X.At ∅ .nil hp.empty ∅

namespace Engine

variable (P : Engine H K)

def rate (P : Engine H K) (hp : Parametric.Heap H logBudget) :=
  P.cells*(1+hp.factor)+P.slack+2*P.multiplier*hp.factor+10

theorem peak_bound {a B n} (rep : hp.rep a B n) :
    P.peak hp a n≤P.rate hp*(1+n) := by
  unfold peak
  calc
    _ ≤ P.cells*(1+n+hp.factor*(1+n)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (hp.space_bound rep) _)
    _ = P.cells*(1+hp.factor)*(1+n) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold rate;omega)

theorem charge {a : H} {n extra extra' work fee : ℕ} {next : TimeM ℕ H}
    (cost : work+extra'≤extra+P.multiplier*next.time+P.slack*logBudget n)
    (functional : next.time+hp.potential next.ret≤hp.potential a+hp.factor*(logBudget n+1))
    (portCost : fee≤10) :
    work+fee+(extra'+P.multiplier*hp.potential next.ret) ≤
      extra+P.multiplier*hp.potential a+P.rate hp*logBudget n := by
  have service := Nat.mul_le_mul_left P.multiplier functional
  have positive : 1≤logBudget n := Nat.le_add_right 1 _
  have pay := Nat.mul_le_mul_left (P.multiplier*hp.factor) positive
  simp only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at service
  simp only [rate,Nat.add_mul,Nat.mul_assoc 2]
  omega

end Engine
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
