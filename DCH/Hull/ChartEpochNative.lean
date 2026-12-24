module

public import DCH.Hull.ChartEpochCommands
import Mathlib.Tactic

/-! Both rounds share the same roster maintenance, ticket back link
and journal dispatcher. The remaining publication obligations are
per command and the prefix returns a physical ticket or locator. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine HeapFrame Parametric IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {P : Compiler hs hp K} {X : Index hp} {mono : Monotone D} {G : Driver K}

theorem Actions.publisher (actions : Actions X mono P G) : Publisher X mono (P.selected G) := by
  intro j a b plan cr s own frame eq dis big idx ready
  obtain ⟨t,flag,heap,regs,guard_⟩ := G.flag_runs s
  have at_ : Loaded P b a.data.idx plan.journal.ret cr ⟨t.extra,own⟩ := by
    rw [regs]
    exact ⟨ready.1,ready.2,idx⟩
  obtain ⟨u,data,x,work,run,storage,disjoint,post,paid⟩ :=
    actions.loop_runs _ t (heap.trans eq) dis big guard_ at_
  have cap : s.size≤P.room j+frame.keys.card := by
    have after := run.input_size
    unfold Store.size at after ⊢
    rw [heap] at after;exact after
  refine ⟨u,data,x,_,(Routine.seq_runs (port 0) flag run).mono le_rfl (max_le cap le_rfl),
    storage,disjoint,selected_ready.mpr post,?_⟩
  change 4+1+work+x≤cr+(P.front.multiplier+21)*(batch b a.data.idx plan.journal.ret).time+
    (P.front.slack+6)*(j+1)
  rw [Nat.add_mul P.front.slack]
  omega

theorem Compiler.Prefix.selected {routine : Routine (9+K) 6} {a b : State hs hp j}
    {plan : Plan} {ps cr s frame} (started : P.Prefix routine a b plan ps cr s frame)
    (G : Driver K) : (P.selected G).Prefix routine a b plan ps cr s frame := by
  obtain ⟨t,h,x,k,run,heap,away,post,pay⟩ := started
  exact ⟨t,h,x,k,run,heap,away,post,pay.trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right P.front.multiplier 21)) _)
    (Nat.mul_le_mul_right _ (Nat.le_add_right P.front.slack 6)))⟩

theorem Front.selected (start : Front X mono P) (G : Driver K) :
    Front X mono (P.selected G) where
  initial := start.initial
  empty := start.empty
  size := fun big fit ok => start.size big fit (selected_ready.mp ok)
  add := by
    intro j a cr s own frame eq dis ok p big room fresh arg
    exact (start.add s eq dis (selected_ready.mp ok) p big room fresh arg).selected G
  erase := by
    intro j a cr s own frame eq dis ok fit p big live arg
    exact (start.erase s eq dis (selected_ready.mp ok) fit p big live arg).selected G

theorem nativePoints (start : Native X mono P) (actions : Actions X mono P G) :
    Points (updates hs hp mono) (layer hs X) (P.routed.selected G).target :=
  points (start.front.selected G) (Publisher.routed (P:=P.selected G) actions.publisher)

theorem firstFixed {Q : Compiler hs baseHeap K}
    (start : Native mutableBase base_mono Q) (actions : Actions mutableBase base_mono Q G) :
    Fixed (inner hs).toEpochUpdates (layer hs mutableBase)
      ((Q.routed.selected G).program base_mono).assembled :=
  innerFixed (start.front.selected G) (Publisher.routed (P:=Q.selected G) actions.publisher)

def secondPoints {Q : Compiler hs ((inner hs).heap base_mono) K}
    (start : Native (firstIndex hs) (boost_mono base_mono) Q)
    (actions : Actions (firstIndex hs) (boost_mono base_mono) Q G) :
    PointEdits hs K := ⟨_,nativePoints start actions⟩

def nativeEditor {Q : Compiler hs ((inner hs).heap base_mono) K}
    (start : Native (firstIndex hs) (boost_mono base_mono) Q)
    (actions : Actions (firstIndex hs) (boost_mono base_mono) Q G) :
    Editor (optimal hs) (K+8) := pointEditor hs (secondPoints start actions)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
