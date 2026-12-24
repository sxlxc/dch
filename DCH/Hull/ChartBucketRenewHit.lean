module

public import DCH.Hull.ChartBucketCarryComplete
public import DCH.Hull.ChartBucketFirstCommand
import Mathlib.Tactic

/-! Specialize the actual endpoint program to a returning key. This
branch performs the complete native search and comparison and frees
the copied search stack. No address barrier or edit layout is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf Report endpoints)
open BucketMemory.Native.Historical (Preserves SideAt)
open Merger.Physical.BridgeCode (Script Atom ops)
open Seek Seek.Up
open scoped Classical


def hitCharge (N M : ℕ) (c : Config) (idx : Epoch) (x : Leaf) :=
  Seek.factor N*keyTime c idx x+Seek.base+M+20

variable {c : Config} {idx : Epoch} {fb : Row} {x : Leaf} {q : Rows 6} {k i N M : ℕ}
    {t : Sentinels.Symbolic.Tree (k+1)} {m : Fleet} {side : Word}

theorem hit_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (e : Fin 16→Word) (w : Fin 2→Word)
    (old : Archive c s.heap m idx q fb) (ready : Stream.Stable c s.heap m idx fb side)
    (root : idx.tree.root=.live (k+1) t)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (NavigationRoute.port 22)=.ptr i) (atNode : s.reg (NavigationRoute.port 20)=c.root)
    (link : s.reg (NavigationRoute.port 21)=side) (hit : order c x (k+1) t=.eq) :
    ∃dst,Carry.program.Runs (Carry.bank s e w) dst (hitCharge N M c idx x) (s.size+1+Seek.count c x (k+1) t) ∧
      dst.heap=s.heap := by
  obtain ⟨u,first,found,_,test⟩ := search_runs limit compareTime s old ready root x input query atNode link e
  have before := Carry.bank_runs e w first
  have guard_ : Carry.eq.target (Carry.bank u e w)=some true := by
    rw [decide_eq_true hit] at test
    simpa only [Carry.eq,Carry.route,Carry.bank,Comparison.target,Store.extend,Fin.addCases_left,same] using! test
  obtain ⟨z,call,heap⟩ := clearFull_runs found
  have branch_ := Routine.branch_runs (P:=Carry.banked clearFull) (Q:=Carry.proceed)
    guard_ (Carry.bank_runs e w call)
  have both := Routine.seq_runs (Carry.route 46) before branch_
  have cap := first.output_size
  have initial : (Carry.bank u e w).size=u.size := rfl
  have cost_ := expense_le (c:=c) N x root
  refine ⟨_,both.mono ?_ (by omega),heap⟩
  unfold searchTime Seek.price hitCharge
  omega

theorem wide_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Carry.Wide)
    (old : Archive c s.heap m idx q fb) (ready : Stream.Stable c s.heap m idx fb side)
    (root : idx.tree.root=.live (k+1) t) (cached : Cached idx.tree.extents (k+1) t)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (Carry.route 22)=.ptr i) (atNode : s.reg (Carry.route 20)=c.root)
    (link : s.reg (Carry.route 21)=side) (hit : order c x (k+1) t=.eq) :
    ∃dst,Carry.program.Runs s dst (hitCharge N M c idx x) (s.size+1+Seek.count c x (k+1) t) ∧
      dst.heap=s.heap ∧ Split.inserted c idx x=First.reserve idx := by
  let u := s.base (R:=PageKeyMachine.Width+47+16) (K:=2)
  obtain ⟨dst,run,heap⟩ := hit_runs limit compareTime (u.base (K:=16))
    (u.extra (K:=16) (R:=PageKeyMachine.Width+47)) (s.extra (K:=2) (R:=PageKeyMachine.Width+47+16))
    old ready root input query atNode link hit
  unfold Carry.bank u at run
  rw [Store.extend_base,Store.extend_base] at run
  exact ⟨dst,run,heap,inserted_hit root cached hit⟩

theorem stable_reserve {h : Rows 6} (old : Stream.Stable c h m idx fb side) :
    Stream.Stable c h m (First.reserve idx) fb side := by
  obtain ⟨d,published,keep,away⟩ := old.footprint
  exact ⟨d,⟨published.hierarchy,published.links⟩,keep,away⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Renew
