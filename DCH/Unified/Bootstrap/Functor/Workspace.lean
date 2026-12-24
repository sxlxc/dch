module

public import DCH.Unified.Bootstrap.Functor.PoolCost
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

def baseSpace (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  navSpace S M.toMergerSpec + (2 * J.C + 6)

def middleSpace (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  baseSpace J S + 6 * J.C + 70

def updateSpace (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  middleSpace J S + (2 * S.spaceC + 9) * navSpace S M.toMergerSpec +
    navSpace S M.toMergerSpec + 3 * S.spaceC + 102

variable {k : ℕ} {y : Image S j}

theorem Valid.size_bound (ok : Valid J cp u x amount)
    (heap : s.heap = x.data ∪ f) (dis : x.data.Disjoint f)
    (fit : u.data.count + 2 ^ j + 1 ≤ k) :
    s.size ≤ baseSpace J S * k + f.keys.card := by
  change s.heap.keys.card ≤ _
  rw [heap, rows_union_card dis, Image.data, rows_union_card ok.apart, baseSpace, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    (ok.navigation_space.trans (Nat.mul_le_mul_left _ fit))
    (ok.primary.linear.trans (Nat.mul_le_mul_left _ (show u.data.count + 2 ^ j ≤ k by omega)))) le_rfl

theorem middle_bound {n size : ℕ}
    (bound : size ≤ baseSpace J S * k + f.keys.card + 3) (fit : n + 1 ≤ k) :
    size ≤ middleSpace J S * k + f.keys.card ∧
    addLimit J size n + 6 ≤ middleSpace J S * k + f.keys.card ∧
    eraseSpace J size n + 6 ≤ middleSpace J S * k + f.keys.card := by
  have cap := Nat.mul_le_mul_left J.C fit
  have le := Nat.mul_le_mul_left J.C (show 1 + n ≤ k by omega)
  unfold middleSpace addLimit carrySpace eraseSpace
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one] at cap le ⊢
  omega

theorem Valid.capacity_bound (ok : Valid J cp u x amount) (fit : u.data.count + 2 ^ j + 1 ≤ k) :
    x.runImage.nf + x.runImage.cap ≤ navSpace S M.toMergerSpec * k := by
  obtain ⟨_, mirror, _⟩ := ok.mirror
  exact (nav_space u mirror ok.primary.large ok.book ok.nav).trans (Nat.mul_le_mul_left _ fit)

theorem Staged.workspace (h : Staged u s t x u' p cs f q)
    (ok : Valid J cp u x amount) {balance : ℕ} (next : Valid J cp u' y balance)
    (fit : u.data.count + 2 ^ j + 1 ≤ k) (fit' : u'.data.count + 2 ^ j + 1 ≤ k)
    (size : t.size ≤ middleSpace J S * k + f.keys.card)
    (arcs : runArcs (cs.map (RecordKeys.Call.named u'.book.tag)) ≤ 2 * k) :
    q.peak u' cs f t y ≤ updateSpace J S * k + f.keys.card := by
  have before := ok.capacity_bound fit
  have after := next.capacity_bound fit'
  have reserve : q.a.reserve ≤ navSpace S M.toMergerSpec * k := by
    unfold RunImage.reserve; rw [h.cap]; omega
  have mem : q.pool.keys.card + (primaryRows q.layout ∪ f).keys.card ≤ t.size := by
    change _ ≤ t.heap.keys.card
    rw [h.heap, rows_union_card h.dis, rows_union_card h.poolDis]; omega
  have mul := Nat.mul_le_mul_left (2 * S.spaceC + 9)
    (show y.runImage.nf ≤ navSpace S M.toMergerSpec * k by omega)
  have vol := Nat.mul_le_mul_left S.spaceC arcs
  have posK : 1 ≤ k := (Nat.le_add_left _ _).trans fit
  have boundK : u'.data.count ≤ k := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans fit')
  have pos := Nat.le_mul_of_pos_right S.spaceC (show 0 < k by omega)
  have lines := u'.allocated
  unfold Job.peak replayPeak updateSpace
  rw [Finset.card_range]
  simp only [Nat.add_mul, Nat.mul_assoc] at mul ⊢
  rw [← Nat.mul_assoc, Nat.mul_comm S.spaceC 2, Nat.mul_assoc] at vol
  apply max_le <;> omega

end DCH.Unified.Bootstrap.Functor
