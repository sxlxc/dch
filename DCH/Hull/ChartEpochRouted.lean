module

public import DCH.Hull.ChartEpochRounds
public import DCH.Hull.ChartEpochTicket
import Mathlib.Tactic

/-! Compose the live list primitives with a native journal prefix.
The prefix supplies an owner on insertion or a locator on deletion.
The resulting program performs the roster edit and then commits the
symbolic journal. Its additional peak is one row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine HeapFrame Parametric Kinetic
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {P : Compiler hs hp K} {X : Index hp} {mono : Monotone D}

namespace Compiler

variable (P : Compiler hs hp K)

def routed : Compiler hs hp K :=
  { P with front :=
    { P.front with
      add := .seq (port 0) P.front.add (Roster.boundInsert P.front.header)
      erase := .seq (port 0) P.front.erase (Roster.edit P.front.header true (Roster.splice.code 7))
      slack := P.front.slack+49
      cells := P.front.cells+1 } }

theorem extra (j : ℕ) : P.room j+1≤P.routed.room j := by
  change P.front.cells*(1+2^(j+1))+1≤(P.front.cells+1)*(1+2^(j+1))
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left (Nat.le_add_right ..) _

theorem room_mono (j : ℕ) : P.room j≤P.routed.room j :=
  (Nat.le_succ _).trans (P.extra j)

def Started (routine : Routine (9+K) 6) (a : State hs hp j) (plan : Plan)
    (cr : ℕ) (s : Memory K 6) (frame : Rows 6)
    (post : (v : Roster.Image a) → Memory K 6 → Rows 6 → ℕ → Prop) : Prop :=
  ∃ (t : Memory K 6) (own : Rows 6) (v : Roster.Image a) (x work : ℕ),
    routine.Runs s t work (P.room j+frame.keys.card) ∧ t.heap=own ∪ frame ∧
    own.Disjoint frame ∧ Roster.Mounted P.front.header ⟨t.extra,own⟩ v ∧
    work+x≤cr+P.front.multiplier*plan.front+P.front.slack*(j+1) ∧ post v t own x

def Added (a b : State hs hp j) (plan : Plan) (p : Point)
    (v : Roster.Image a) (t : Memory K 6) (own : Rows 6) (x : ℕ) : Prop :=
  Argument t p ∧ ∃ticket r,t.reg (port 4)=.ptr ticket ∧
    own.lookup ticket=some r ∧ ticket∉v.live ∧
    ∀ {z : Roster.Image b} {u k}, Roster.Bound P.front.header v p t own ticket r z u k →
      P.queued b a.data.idx plan.journal.ret x ⟨u.extra,k⟩

def Removed (a b : State hs hp j) (plan : Plan) (p : Point)
    (v : Roster.Image a) (t : Memory K 6) (own : Rows 6) (x : ℕ) : Prop :=
  ∃ i∈v.live,v.values i=p ∧ t.reg (port 6)=.ptr i ∧
    ∀ {z : Roster.Image b} {u k}, Roster.Erased P.front.header v i t own z u k →
      P.queued b a.data.idx plan.journal.ret x ⟨u.extra,k⟩

end Compiler

structure Native (X : Index hp) (mono : Monotone D) (P : Compiler hs hp K) : Prop where
  distinct : Roster.Distinct P.front.header
  initial : P.front.privateState ((updates hs hp mono).init 256).ret 0 ⟨fun _ => .nil,∅⟩
  empty : ∀ {j},256≤j → P.front.privateState ((updates hs hp mono).init (j+1)).ret 0
    ⟨P.front.header.emptyRegs (j+1),∅⟩
  size : ∀ {j} {a : State hs hp j} {cr m}, 256≤j → a.data.count≤2^(j+1) →
    Ready (layer hs X) (P.program mono) a cr m → m.size≤P.room j
  add : ∀ {j} {a : State hs hp j} {cr} (s : Memory K 6) {own frame : Rows 6},
    s.heap=own ∪ frame → own.Disjoint frame →
    Ready (layer hs X) (P.program mono) a cr ⟨s.extra,own⟩ →
    ∀ p big room fresh, Argument s p →
    let z := emitAdd a p big room fresh
    P.Started P.front.add a z cr s frame (P.Added a (a.add p big room fresh).ret z p)
  erase : ∀ {j} {a : State hs hp j} {cr} (s : Memory K 6) {own frame : Rows 6},
    s.heap=own ∪ frame → own.Disjoint frame →
    Ready (layer hs X) (P.program mono) a cr ⟨s.extra,own⟩ →
    a.data.count<2^(j+1) → ∀ p big live, Argument s p →
    let z := emitErase a p big live
    P.Started P.front.erase a z cr s frame (P.Removed a (a.erase p big live).ret z p)

theorem routed_ready {a : State hs hp j} {cr m} :
    Ready (layer hs X) (P.routed.program mono) a cr m ↔
      Ready (layer hs X) (P.program mono) a cr m :=
  ⟨fun r => ⟨r.private_,r.closed,r.query⟩,fun r => ⟨r.private_,r.closed,r.query⟩⟩

theorem Publisher.routed (ok : Publisher X mono P) : Publisher X mono P.routed := by
  intro j a b plan cr s own frame eq dis big index prepared
  obtain ⟨t,h,x,k,go,heap,away,ready,pay⟩ := ok (a:=a) (b:=b) (plan:=plan)
    s eq dis big index prepared
  exact ⟨t,h,x,k,go.mono le_rfl (Nat.add_le_add_right (P.room_mono j) _),
    heap,away,routed_ready.mpr ready,pay.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_add_right P.front.slack 49)) _)⟩

theorem Native.front (ok : Native X mono P) : Front X mono P.routed where
  initial := ok.initial
  empty := ok.empty
  size := fun big fit ready => (ok.size big fit (routed_ready.mp ready)).trans (P.room_mono _)
  add := by
    intro j a cr s own frame union dis ready p big room fresh arg
    obtain ⟨t,h,v,x,w,go,heap,away,mounted,cost,arg',ticket,r,handle,rd,miss,queued⟩ :=
      ok.add s union dis (routed_ready.mp ready) p big room fresh arg
    obtain ⟨u,k,z,run,store,apart,done⟩ :=
      Roster.bound_insert_runs ok.distinct t p big room fresh heap away mounted arg' handle rd miss
    have call := Routine.seq_runs (port 0) go run
    have space := go.output_size
    have grow := P.extra j
    refine ⟨u,k,x,w+1+48,call.mono le_rfl (by omega),store,apart,
      ⟨queued done,?_⟩,?_⟩
    · rw [←add_scan a p big room fresh]
      exact done.mounted.stored
    · change _≤cr+P.front.multiplier*_+(P.front.slack+49)*(j+1)
      rw [Nat.add_mul]
      omega
  erase := by
    intro j a cr s own frame union dis ready fit p big live arg
    obtain ⟨t,h,v,x,w,go,heap,away,mounted,cost,i,hit,value,loc,queued⟩ :=
      ok.erase s union dis (routed_ready.mp ready) fit p big live arg
    obtain ⟨u,k,z,run,store,apart,done⟩ :=
      Roster.delete_runs ok.distinct t p big live heap away mounted hit value loc
    have call := Routine.seq_runs (port 0) go run
    refine ⟨u,k,x,w+1+37,call.mono le_rfl ((max_le le_rfl go.output_size).trans
      (Nat.add_le_add_right (P.room_mono j) _)),store,apart,⟨queued done,?_⟩,?_⟩
    · rw [←erase_scan a p big live]
      exact done.mounted.stored
    · change _≤cr+P.front.multiplier*_+(P.front.slack+49)*(j+1)
      rw [Nat.add_mul]
      omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
