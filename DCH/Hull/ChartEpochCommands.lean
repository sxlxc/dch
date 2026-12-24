module

public import DCH.Hull.ChartEpochDispatch
import Mathlib.Tactic

/-! Sufficient interface for each individual journal call. The control
program pays for its own traversal and branching with 21 instructions
per call and 6 at entry and return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine HeapFrame Parametric IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {P : Compiler hs hp K} {X : Index hp} {mono : Monotone D} {G : Driver K}

abbrev IndexState (_hp : Parametric.Heap V D) := Sentinels.Symbolic.Mutable V

def one (b : State hs hp j) (idx : IndexState hp) (c : SCall) :=
  c.exec hp.toVerticalHeap b.book.decode (Sentinels.Symbolic.powers b.book.tag) b.book.tag j idx

def batch (b : State hs hp j) (idx : IndexState hp) (cs : List SCall) :=
  ExecSymbolic hp.toVerticalHeap b.book.decode b.book.tag j idx cs

theorem one_pos (b : State hs hp j) (idx : IndexState hp) (c : SCall) :
    1≤(one b idx c).time := by
  cases c with
  | erase => exact Nat.le_add_left ..
  | publish =>
    simp only [one,Sentinels.Symbolic.Call.exec,Sentinels.Symbolic.transact]
    omega

structure Loaded (P : Compiler hs hp K) (b : State hs hp j) (idx : IndexState hp)
    (cs : List SCall) (cr : ℕ) (m : Store K 6) : Prop where
  queued : P.queued b idx cs cr m
  header : P.front.header.Stored j b.data.scan.ret m
  index : b.data.idx=(batch b idx cs).ret.data

structure Actions (X : Index hp) (mono : Monotone D) (P : Compiler hs hp K)
    (G : Driver K) : Prop where
  finish : ∀ {j} {b : State hs hp j} {idx cr m},256≤j →
    Loaded P b idx [] cr m → m.reg G.cursor=.nil ∧
      Ready (layer hs X) (P.program mono) b cr m ∧ m.size≤P.room j
  step : ∀ {j} {b : State hs hp j} {idx c cs cr} (s : Memory K 6) {own frame : Rows 6},
    s.heap=own ∪ frame → own.Disjoint frame → 256≤j → G.Guard s →
    Loaded P b idx (c::cs) cr ⟨s.extra,own⟩ →
    let out := one b idx c
    ∃ i row t after x work, s.extra G.cursor=.ptr i ∧ own.lookup i=some row ∧
      decide (row 1=.nil)=Driver.kind c ∧
      (G.callee c).Runs (G.loaded s i row) t work (P.room j+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧
      P.queued b out.ret.data cs x ⟨t.extra,after⟩ ∧
      P.front.header.Stored j b.data.scan.ret ⟨t.extra,after⟩ ∧
      work+x≤cr+P.front.multiplier*out.time

def Compiler.selected (P : Compiler hs hp K) (G : Driver K) : Compiler hs hp K :=
  { P with commit := G.program
           front := { P.front with multiplier := P.front.multiplier+21
                                   slack := P.front.slack+6 } }

theorem selected_ready {b : State hs hp j} {cr m} :
    Ready (layer hs X) ((P.selected G).program mono) b cr m ↔
      Ready (layer hs X) (P.program mono) b cr m :=
  ⟨fun r => ⟨r.private_,r.closed,r.query⟩,fun r => ⟨r.private_,r.closed,r.query⟩⟩

theorem Actions.loop_runs (actions : Actions X mono P G) {b : State hs hp j}
    {idx : IndexState hp} (cs : List SCall) (s : Memory K 6) {own frame : Rows 6} {cr}
    (eq : s.heap=own ∪ frame) (dis : own.Disjoint frame) (big : 256≤j) (flag : G.Guard s)
    (at_ : Loaded P b idx cs cr ⟨s.extra,own⟩) :
    ∃ t after x work, G.loop.Runs s t work (P.room j+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Ready (layer hs X) (P.program mono) b x ⟨t.extra,after⟩ ∧
      work+x≤cr+(P.front.multiplier+21)*(batch b idx cs).time+1 := by
  induction cs generalizing idx s own cr with
  | nil =>
    obtain ⟨empty,ready,size⟩ := actions.finish big at_
    have stop := flag.test
    change s.extra G.cursor=.nil at empty
    simp only [empty,ne_eq,not_true_eq_false,decide_false] at stop
    refine ⟨s,own,cr,1,(Routine.while_done stop).mono le_rfl ?_,eq,dis,ready,by omega⟩
    unfold Store.size
    rw [eq,Finmap.keys_union]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add_right size _)
  | cons c cs ih =>
    obtain ⟨i,r,t,data,x,w,ptr,rd,kind,go,heap,apart,queued,hdr,paid⟩ :=
      actions.step s eq dis big flag at_
    have run := G.fetch_runs s ptr (by rw [eq,Finmap.lookup_union_left
      (Finmap.mem_of_lookup_eq_some rd)];exact rd)
    have branch := G.dispatch_runs flag kind go
    obtain ⟨u,tail,mem,regs,active⟩ := G.flag_runs t
    have body_ := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) branch tail)
    have now : Loaded P b (one b idx c).ret.data cs x ⟨u.extra,data⟩ := by
      rw [regs];exact ⟨queued,hdr,at_.index⟩
    obtain ⟨v,k,y,rtime,loop,union,away,result,price⟩ :=
      ih u (mem.trans heap) apart active now
    have yes := flag.test
    simp only [ptr,ne_eq,reduceCtorEq,not_false_eq_true,decide_true] at yes
    have full := Routine.while_step yes body_ loop
    have cap : s.size≤P.room j+frame.keys.card := go.input_size
    have fit := go.output_size
    have low := loop.input_size
    refine ⟨v,k,y,w+21+rtime,full.mono (by omega) (by omega),union,away,result,?_⟩
    have count := one_pos b idx c
    change _≤cr+(P.front.multiplier+21)*((one b idx c).time+
      (batch b (one b idx c).ret.data cs).time)+1
    rw [Nat.mul_add,Nat.add_mul]
    omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
