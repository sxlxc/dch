module

public import DCH.Hull.ChartEpochJob
import Mathlib.Tactic

/-! Composition at the journal boundary. A prefix constructs the
primary result, live list and stream of symbolic calls. The same
publication routine serves both signs of the edit and must leave the
physical query layer and complete allocation chain on its output. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog Cslib.Algorithms.Lean
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D}
  {j K : ℕ}

abbrev State (hs : Merger.Spec ops rep φ C) (hp : Parametric.Heap H D) :=
  Tagged hs hp.toVerticalHeap

def layer (hs : Merger.Spec ops rep φ C) (X : Index hp) : View (State hs hp) :=
  fun {j} a => Layer X j a.data.idx a.book.tag

def updates (hs : Merger.Spec ops rep φ C) (hp : Parametric.Heap H D) (mono : Monotone D) :=
  Tagged.updates hs hp.toVerticalHeap mono

structure Compiler (hs : Merger.Spec ops rep φ C) (hp : Parametric.Heap H D) (K : ℕ) where
  front : PointProgram (State hs hp) K
  commit : Routine (9+K) 6
  queued : {j : ℕ} → State hs hp j → Sentinels.Symbolic.Mutable H →
    List SCall → ℕ → Store K 6 → Prop

namespace Compiler
variable (P : Compiler hs hp K)

def target : PointProgram (State hs hp) K :=
  { P.front with
    add := .seq (port 0) P.front.add P.commit
    erase := .seq (port 0) P.front.erase P.commit
    slack := 2*P.front.slack+1 }

abbrev program (mono : Monotone D) := P.target.program (updates hs hp mono)

def room (j : ℕ) := P.front.cells*(1+2^(j+1))

def Prepared (a b : State hs hp j) (cs : List SCall) (ps : List Point)
    (x : ℕ) (m : Store K 6) : Prop :=
  P.queued b a.data.idx cs x m ∧ P.front.header.Stored j ps m

def Prefix (routine : Routine (9+K) 6) (a b : State hs hp j) (plan : Plan)
    (ps : List Point) (cr : ℕ) (s : Memory K 6) (frame : Rows 6) : Prop :=
  ∃ t own x work, routine.Runs s t work (P.room j+frame.keys.card) ∧
    t.heap=own ∪ frame ∧ own.Disjoint frame ∧
    P.Prepared a b plan.journal.ret ps x ⟨t.extra,own⟩ ∧
    work+x≤cr+P.front.multiplier*plan.front+P.front.slack*(j+1)

end Compiler

variable {P : Compiler hs hp K} {X : Index hp} {mono : Monotone D}

structure Front (X : Index hp) (mono : Monotone D) (P : Compiler hs hp K) : Prop where
  initial : P.front.privateState ((updates hs hp mono).init 256).ret 0 ⟨fun _ => .nil,∅⟩
  empty : ∀ {j},256≤j → P.front.privateState ((updates hs hp mono).init (j+1)).ret 0
    ⟨P.front.header.emptyRegs (j+1),∅⟩
  size : ∀ {j} {a : State hs hp j} {cr m}, 256≤j → a.data.count≤2^(j+1) →
    Ready (layer hs X) (P.program mono) a cr m → m.size≤P.room j
  add : ∀ {j} {a : State hs hp j} {cr} (s : Memory K 6) {own frame : Rows 6},
    s.heap=own ∪ frame → own.Disjoint frame →
    Ready (layer hs X) (P.program mono) a cr ⟨s.extra,own⟩ →
    ∀ p big room fresh, Argument s p →
    P.Prefix P.front.add a (a.add p big room fresh).ret (emitAdd a p big room fresh)
      (p::a.data.scan.ret) cr s frame
  erase : ∀ {j} {a : State hs hp j} {cr} (s : Memory K 6) {own frame : Rows 6},
    s.heap=own ∪ frame → own.Disjoint frame →
    Ready (layer hs X) (P.program mono) a cr ⟨s.extra,own⟩ →
    a.data.count<2^(j+1) → ∀ p big live, Argument s p →
    P.Prefix P.front.erase a (a.erase p big live).ret (emitErase a p big live)
      (a.data.scan.ret.erase p) cr s frame

def Publisher (X : Index hp) (mono : Monotone D) (P : Compiler hs hp K) : Prop :=
  ∀ {j} {a b : State hs hp j} {plan : Plan} {cr} (s : Memory K 6) {own frame : Rows 6},
    s.heap=own ∪ frame → own.Disjoint frame → 256≤j →
    b.data.idx=(publish a b plan).ret.data →
    P.Prepared a b plan.journal.ret b.data.scan.ret cr ⟨s.extra,own⟩ →
    ∃ t after x work,P.commit.Runs s t work (P.room j+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Ready (layer hs X) (P.program mono) b x ⟨t.extra,after⟩ ∧
      work+x≤cr+P.front.multiplier*(publish a b plan).time+P.front.slack*(j+1)

theorem Publisher.execute (ok : Publisher X mono P) {a : State hs hp j}
    {v : TimeM ℕ (State hs hp j)} {plan : Plan} {ps : List Point}
    {routine : Routine (9+K) 6} {s : Memory K 6} {frame cr}
    (big : 256≤j) (step : Executes a v plan ps)
    (first : P.Prefix routine a v.ret plan ps cr s frame) :
    (P.program mono).Call (layer hs X) (.seq (port 0) routine P.commit) j cr s frame v
      (P.target.slack*(j+1)) (fun _ _ => True) := by
  obtain ⟨t,h,x,k,run,heap,away,prepared,cost⟩ := first
  rw [←step.order] at prepared
  obtain ⟨u,data,y,w,go,store,sep_,ready,paid⟩ :=
    ok (a:=a) (b:=v.ret) (plan:=plan) t heap away big step.index prepared
  have both := Routine.seq_runs (port 0) run go
  refine ⟨u,data,y,_,both.mono le_rfl (max_le le_rfl le_rfl),store,sep_,ready,?_,trivial⟩
  change k+1+w+y≤cr+P.front.multiplier*v.time+(2*P.front.slack+1)*(j+1)
  have cover := Nat.mul_le_mul_left P.front.multiplier step.price
  rw [Nat.mul_add,Nat.mul_add] at cover
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem points (prefix_ : Front X mono P) (last : Publisher X mono P) :
    Points (updates hs hp mono) (layer hs X) P.target where
  initial := prefix_.initial
  empty := prefix_.empty
  size := prefix_.size
  insert := by
    intro j a cr s own frame eq dis ready p big room fresh arg
    exact last.execute big (add_exact a p big room fresh)
      (prefix_.add s eq dis ready p big room fresh arg)
  remove := by
    intro j a cr s own frame eq dis ready fit p big live arg
    exact last.execute big (erase_exact a p big live)
      (prefix_.erase s eq dis ready fit p big live arg)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
