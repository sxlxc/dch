module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Ride
import Mathlib.Tactic

/-! Both orientations of the path cover the full original span, independently of whether adjacent cuts have a clear locator between them. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

open DisjointCoreCreate.Bridge (Consecutive)
variable {u v w m n : Loc} {R : State → Prop}

open SymbolicApply
open TieBookWrapper (Row)
variable {h : Heap} {east : Bool} {row : Row} {i : ℕ}

variable (srf : Surface x sd f τ T H)

include srf
theorem Surface.road (fallback : Loc) :
    ∃ loc : Point → Loc, (∀ v ∈ x.lane sd, loc (v.eval τ) = v) ∧
      (∀ z ∈ ClippedChain (reps x sd τ) ∅, loc z ∈ x.lane sd) ∧
      ∀ east, Road east (reps x sd τ) ∅ τ f loc := by
  let loc (z : Point) := if m : ∃ p ∈ x.lane sd, p.eval τ = z then m.choose else fallback
  have inv (p) (m : p ∈ x.lane sd) : loc (p.eval τ) = p := by
    have yes : ∃ q ∈ x.lane sd, q.eval τ = p.eval τ := ⟨_,m,rfl⟩
    rw [show loc (p.eval τ) = yes.choose from dite_eq_left yes]
    exact Contact.lane_inj srf.lane yes.choose_spec.1 m (congrArg Prod.fst yes.choose_spec.2)
  have info (a) (ma : a ∈ ClippedChain (reps x sd τ) ∅) :
      loc a ∈ x.lane sd ∧ (loc a).eval τ = a := by
    rw [srf.chain] at ma
    obtain ⟨_,m,_,rfl⟩ := mem_reps.mp ma
    rw [inv _ m];exact ⟨m,rfl⟩
  refine ⟨loc,inv,fun _ m => (info _ m).1,fun east => ⟨fun _ m => (info _ m).2,
    fun _ m => srf.lane.pin.caches _ (info _ m).1,?_⟩⟩
  intro a b arc
  have p := info _ arc.1
  have q := info _ arc.2.1
  have step := srf.arrow p.1 q.1 (by rw [p.2,q.2];exact arc)
  cases east
  · exact step.2.climb srf
  exact step.1.climb srf

theorem Surface.upper :
    upperVertices (reps x sd τ) = (reps x sd τ : Set Point) := by
  simpa [ClippedChain,upperVertices,clippedRegion] using srf.chain

theorem Surface.cover (m : P ∈ UpperChain T) :
    (∃ l ∈ UpperChain (reps x sd τ), l.1 ≤ P.1) ∧
    ∃ r ∈ UpperChain (reps x sd τ), P.1 ≤ r.1 := by
  rw [←srf.lane.chain.order] at m
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  have exp (v : Loc) (mv : v ∈ x.lane sd) (op : Exposed (x.lane sd) v) :
      v.eval τ ∈ UpperChain (reps x sd τ) := by
    rw [mem_upperChain,srf.upper]
    exact mem_reps.mpr ⟨v,mv,op,rfl⟩
  cases own : a.shortcut with
  | none =>
    have at_ := exp _ ma (.inl own)
    exact ⟨⟨_,at_,le_rfl⟩,_,at_,le_rfl⟩
  | some i =>
    obtain ⟨k,mk,rfl⟩ := srf.lane.pin.owner _ ma _ own
    obtain ⟨m,u,v,n,run⟩ := srf.run false mk
    have range := run.range srf ma own
    exact ⟨⟨_,exp _ run.first.mem.2 run.exposed.1,range.1⟩,_,exp _ run.last.mem.1 run.exposed.2,
      range.2⟩

theorem Surface.inner {z : ℝ} (dom : InnerSpan (UpperChain T) z) :
    InnerSpan (UpperChain (reps x sd τ)) z := by
  obtain ⟨⟨l,ml,lt⟩,r,mr,gt⟩ := dom
  obtain ⟨p,mp,le⟩ := (srf.cover ml).1
  obtain ⟨q,mq,ge⟩ := (srf.cover mr).2
  exact ⟨⟨_,mp,le.trans_lt lt⟩,_,mq,gt.trans_le ge⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
