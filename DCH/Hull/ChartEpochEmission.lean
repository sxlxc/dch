module

public import DCH.Hull.ChartEpochController
import Mathlib.Tactic

/-! The prefix proof permits a primary implementation to retain the
saved registry, rewire it, or enlarge the shared arena. The exact
scan order always follows from the new registry representation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

theorem Current.registry {a : State hs hp j} {cr m} (old : P.Current X mono a cr m) :
    P.wiring.Rep a m := old.private_.1.1

theorem Current.auxiliary {a : State hs hp j} {cr m} (old : P.Current X mono a cr m) :
    P.state a cr m := old.private_.1.2

theorem Primary.prefix_runs (ok : P.Primary X mono) {a b : State hs hp j}
    {cr : ℕ} {s : Memory K 6} {own frame : Rows 6} {p : Point}
    (eq : s.heap=own ∪ frame) (apart : own.Disjoint frame)
    (entry : P.Current X mono a cr ⟨s.extra,own⟩)
    (arg : Argument s p) (big : 256≤j) (space : a.data.count≤2^(j+1))
    {ps : List Point} (order : b.data.scan.ret=ps)
    {registry primary : Routine (9+K) 6} {plan : Plan}
    (run : ∃ t k,registry.Runs s t (Registry.rate*(j+1)) (s.size+3) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ P.wiring.Rep b ⟨t.extra,k⟩ ∧
      P.wiring.Preserved s t ∧ P.Unchanged a ⟨s.extra,own⟩ k ∧
      ∃i,t.reg (port 6)=.ptr i ∧ ∃r,k.lookup i=some r ∧
        r 0=.scalar p.1 ∧ r 1=.scalar p.2)
    (next : ∀ {t h},P.Delivered X mono registry a b p cr t h frame →
      P.Emitted primary a b plan cr t frame) :
    P.compiler.Prefix (handoff registry primary) a b plan ps cr s frame := by
  obtain ⟨t,h,go,heap,dis,rep_,pres,keep,loc⟩ := run
  obtain ⟨q,read_,same,regs,point⟩ := recover_runs t heap loc
  have queue : P.Delivered X mono registry a b p cr q h frame :=
    ⟨same.trans heap,dis,by rw [regs];exact rep_,point,
      s,own,t,eq,apart,entry,arg,go,pres,read_,same,regs,keep⟩
  obtain ⟨u,k,x,work,emit,stored,away,complete,packet,paid⟩ := next queue
  have call := Routine.seq_runs (port 0) go (Routine.seq_runs (port 0) read_ emit)
  have limit : s.size+3≤P.compiler.room j+frame.keys.card :=
    handoff_peak (cells:=P.cells) (j:=j) eq (ok.size big space entry)
  refine ⟨u,k,x,_,call.mono le_rfl
    (max_le limit (max_le (go.output_size.trans limit) le_rfl)),stored,away,
    ⟨⟨complete,packet⟩,?_⟩,handoff_price paid⟩
  rw [←order]
  exact complete.stored

theorem allotted (P : Controller hs hp K) (j : ℕ) : P.room j≤P.compiler.room j :=
  Nat.mul_le_mul_right _ (Nat.le_add_right P.cells 3)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
