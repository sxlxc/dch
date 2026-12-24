module

public import DCH.Unified.Bootstrap.Functor.Charges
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

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)

open FunctorEpoch CostShadow

variable {ts ts' pool f : Rows 12} {dir : TicketState} {p : Point} {s t : Mem J S}
  {l : Layout j} {desk : EditStore} {cs : List SCall} {u' : Phase M hp j}
variable {a d : RunImage S} {v w : Mem J S} {q : Job S j}

theorem step_limit {k : ℕ} {y : Image S j} {balance : ℕ}
    (h : Staged u s w x u' p cs f q)
    (ok : Valid J cp u x amount) (next : Valid J cp u' y balance)
    (heap : s.heap = x.data ∪ f) (dis : x.data.Disjoint f)
    (fit : u.data.count + 2 ^ j + 1 ≤ k) (fit' : u'.data.count + 2 ^ j + 1 ≤ k)
    (arcs : runArcs (cs.map (RecordKeys.Call.named u'.book.tag)) ≤ 2 * k)
    {first second third : ℕ}
    (tk : first ≤ s.size + 3) (pre : t.size ≤ first)
    (cost : second ≤ max (addLimit J t.size u.data.count) (eraseSpace J t.size u.data.count))
    (mid : v.size ≤ second) (line : third ≤ v.size + 6) (size : w.size ≤ third) :
    max first (max second (max third (q.peak u' cs f w y))) ≤
      updateSpace J S * k + f.keys.card := by
  have old := ok.size_bound heap dis fit
  have start : s.size + 3 ≤ baseSpace J S * k + f.keys.card + 3 := Nat.add_le_add_right old _
  have len : u.data.count + 1 ≤ k := le_trans
    (Nat.add_le_add_right (Nat.le_add_right _ _) 1) fit
  have first' := (middle_bound (n := u.data.count) start len).1
  obtain ⟨_, add, erase⟩ := middle_bound (pre.trans (tk.trans start)) len
  have rest : second + 6 ≤ middleSpace J S * k + f.keys.card := by omega
  have stage : w.size ≤ middleSpace J S * k + f.keys.card := by omega
  have final := h.workspace ok next fit fit' stage arcs
  have inc := Nat.mul_le_mul_right k (show middleSpace J S ≤ updateSpace J S by
    unfold updateSpace; omega)
  omega

end DCH.Unified.Bootstrap.Functor
