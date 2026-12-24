module

public import DCH.Hull.ChartEpochInitial
import Mathlib.Tactic

/-! Fixed-level edit order. Invoke the shared ticket registry and
roster, recover the affected row, update the primary and emit the
journal, then execute it. Private credits are carried through the
registry phase. The primary can charge its update and journal emission. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D}

structure Controller (hs : Merger.Spec ops rep φ C) (hp : Parametric.Heap V D) (K : ℕ) where
  wiring : Registry.Wiring K
  root : Fin K
  root_ne : root≠wiring.header.level
  insert : Routine (9+K) 6
  remove : Routine (9+K) 6
  driver : Driver K
  state : {j : ℕ} → State hs hp j → ℕ → Store K 6 → Prop
  packet : {j : ℕ} → State hs hp j → IndexState hp → List SCall → ℕ → Store K 6 → Prop
  multiplier : ℕ
  slack : ℕ
  cells : ℕ

namespace Controller
variable (P : Controller hs hp K)

def front : PointProgram (State hs hp) K where
  root := P.root
  header := P.wiring.header
  root_ne := P.root_ne
  live_ne := Ne.symm P.wiring.distinct.level.1
  points_ne := Ne.symm P.wiring.distinct.level.2.1
  arena_ne := Ne.symm P.wiring.distinct.level.2.2
  add := handoff P.wiring.add P.insert
  erase := handoff P.wiring.erase P.remove
  privateState a x m := P.wiring.Rep a m ∧ P.state a x m
  multiplier := P.multiplier
  slack := P.slack+Registry.rate+8
  cells := P.cells+3

def compiler : Compiler hs hp K where
  front := P.front
  commit := P.driver.program
  queued b idx cs x m := P.wiring.Rep b m ∧ P.packet b idx cs x m

def room (j : ℕ) := P.cells*(1+2^(j+1))

def Current (X : Index hp) (mono : Monotone D) (a : State hs hp j) (cr : ℕ) (m : Store K 6) :=
  Ready (layer hs X) (P.compiler.program mono) a cr m

/-- Every old primary, command, and resident row outside the registry
is available at the same address to the continuation. -/
def Unchanged (a : State hs hp j) (m : Store K 6) (h : Rows 6) : Prop :=
  ∃v addr d,P.wiring.Entry a v addr d a.book m ∧
    ∀i∈m.heap.keys,i∉d.area → i∉v.live → h.lookup i=m.heap.lookup i

/-- All the witnesses concern the actual registry run. Port six
identifies the row in the owned heap at primary entry. -/
structure Delivered (X : Index hp) (mono : Monotone D) (op : Routine (9+K) 6)
    (a b : State hs hp j) (p : Point) (cr : ℕ) (t : Memory K 6) (h frame : Rows 6) : Prop where
  heap : t.heap=h ∪ frame
  disjoint : h.Disjoint frame
  registry : P.wiring.Rep b ⟨t.extra,h⟩
  row : Located p t h
  history : ∃ s own u,s.heap=own ∪ frame ∧ own.Disjoint frame ∧
    P.Current X mono a cr ⟨s.extra,own⟩ ∧ Argument s p ∧
    op.Runs s u (Registry.rate*(j+1)) (s.size+3) ∧
    P.wiring.Preserved s u ∧ ((recover K).code (port 0)).Runs u t 6 u.size ∧
    t.heap=u.heap ∧ t.extra=u.extra ∧ P.Unchanged a ⟨s.extra,own⟩ h

def Emitted (op : Routine (9+K) 6) (a b : State hs hp j) (plan : Plan)
    (cr : ℕ) (t : Memory K 6) (frame : Rows 6) :=
  ∃u h x work,op.Runs t u work (P.compiler.room j+frame.keys.card) ∧
    u.heap=h ∪ frame ∧ h.Disjoint frame ∧ P.wiring.Rep b ⟨u.extra,h⟩ ∧
    P.packet b a.data.idx plan.journal.ret x ⟨u.extra,h⟩ ∧
    work+x≤cr+P.multiplier*(plan.primary+plan.journal.time)+P.slack*(j+1)

structure Primary (X : Index hp) (mono : Monotone D) : Prop where
  initial : P.state (Tagged.init hs hp.toVerticalHeap 256).ret 0 ⟨fun _ => .nil,∅⟩
  empty : ∀{j},256≤j → P.state (Tagged.init hs hp.toVerticalHeap (j+1)).ret 0
    ⟨P.wiring.header.emptyRegs (j+1),∅⟩
  size : ∀{j} {a : State hs hp j} {cr m},256≤j → a.data.count≤2^(j+1) →
    P.Current X mono a cr m → m.size≤P.room j
  add : ∀{j} {a : State hs hp j} {cr t h frame} p big room fresh,
    P.Delivered X mono P.wiring.add a (a.add p big room fresh).ret p cr t h frame →
    P.Emitted P.insert a (a.add p big room fresh).ret (emitAdd a p big room fresh) cr t frame
  erase : ∀{j} {a : State hs hp j} {cr t h frame} p big live,
    a.data.count<2^(j+1) →
    P.Delivered X mono P.wiring.erase a (a.erase p big live).ret p cr t h frame →
    P.Emitted P.remove a (a.erase p big live).ret (emitErase a p big live) cr t frame

end Controller
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
