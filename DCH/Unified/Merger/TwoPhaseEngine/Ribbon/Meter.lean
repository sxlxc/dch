module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Step
import Mathlib.Tactic

/-! A passed corner is charged to its own strict column, including an exit from a run whose guard is also covered. -/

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

def steps (back : Bool) (cert : PointCertificate S T H) (z : ℝ) : Finset Point :=
  ((UpperChain (discretize T H)).toFinset).filter fun p =>
    p.1 ∈ Ioo cert.left.1 cert.right.1 ∧ z < axis back p.1

theorem steps_mono {z y : ℝ} (ord : z ≤ y) :
    steps back cert y ⊆ steps back cert z := by
  intro p m
  obtain ⟨v,d,lt⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨v,d,ord.trans_lt lt⟩

def Leap (x : Data) (sd back : Bool) (τ : Params) (cert : PointCertificate S T H)
    (j : ColumnRay.Shot) (P : Point) :=
  Result x sd back τ cert j (Advance x sd back τ cert j (fun _ Q =>
    axis back P.1 < axis back Q.1 ∧ axis back cert.origin.1 < axis back Q.1))

theorem Probe.leap (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (lp : LoopRegs s a) (live : Positioned x sd back τ cert j₀ a P) :
    Good (step back) s (Wing.stepFee back) (Leap x sd back τ cert j₀ P) := by
  obtain ⟨mark,under,side⟩ := live
  have bound : axis back cert.origin.1 ≤ axis back P.1 ∨
      ∃ v, Pair (x.lane sd) back a v ∧ axis back cert.origin.1 ≤ col τ back v := by
    rcases side with le|⟨v,m,_,le⟩
    · exact .inl le
    exact .inr ⟨_,m,le⟩
  apply (probe.step_runs arm lp.2 mark under bound).mono le_rfl
  rintro t ⟨rr,hit|⟨u,Q,loop,next,_,lt,info⟩⟩
  · exact ⟨rr,.inl hit⟩
  refine ⟨rr,.inr ⟨_,_,loop,next,lt,?_⟩⟩
  rcases side with le|⟨v,m,ne,le⟩
  · exact le.trans_lt lt
  rcases info with lt'|cl
  · exact lt'
  -- The direct branch cannot occur from a marked exit.
  exact (ne cl).elim

theorem interior {Z : Point} (p : P ∈ ClippedChain T H) (z : Z ∈ ClippedChain T H)
    (left : axis back P.1 < axis back Q.1) (right : axis back Q.1 < axis back Z.1) :
    InnerSpan (UpperChain T) Q.1 := by
  obtain ⟨⟨a,m,le⟩,b,n,ge⟩ := extreme_span _ p
  obtain ⟨⟨c,r,l⟩,d,u,h⟩ := extreme_span _ z
  cases back <;> simp only [axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff] at left right
  · exact ⟨⟨_,m,le.trans_lt left⟩,_,u,right.trans_le h⟩
  exact ⟨⟨_,r,l.trans_lt right⟩,_,n,left.trans_le ge⟩

def rank (back : Bool) (cert : PointCertificate S T H) (P : Point) :=
  (steps back cert (max (axis back cert.origin.1) (axis back P.1))).card

theorem Probe.smaller (probe : Probe x sd f τ cert j₀ back)
    (p : axis back P.1 < axis back Q.1) (pos : axis back cert.origin.1 < axis back Q.1)
    (live : Positioned x sd back τ cert j₀ u Q)
    (inner : InnerSpan (UpperChain T) Q.1) :
    rank back cert Q < rank back cert P := by
  have hit := (live.1.vertex probe.surface).1
  have past : Q.1 ∈ Ioo cert.left.1 cert.right.1 := by
    refine exit_past probe.setup.edge probe.setup.origin ?_ inner ?_
    · cases back <;> simpa [axis] using pos
    rw [extreme_height _ hit]
    exact live.2.1 pos.le
  unfold rank
  rw [max_eq_right pos.le]
  apply Finset.card_lt_card
  refine ⟨steps_mono (max_le pos.le p.le),fun bad => ?_⟩
  have m : Q ∈ steps back cert (max (axis back cert.origin.1) (axis back P.1)) := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_upperChain.mpr ?_),past,max_lt pos p⟩
    simpa only [ClippedChain,upperVertices,discretize_exact] using hit
  exact lt_irrefl _ (Finset.mem_filter.mp (bad m)).2.2

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
