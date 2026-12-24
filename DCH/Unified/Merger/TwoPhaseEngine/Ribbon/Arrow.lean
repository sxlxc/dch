module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Volume
public import DCH.Unified.Merger.TwoPhaseEngine.WingGeometry
import Mathlib.Tactic

/-! Consecutive representative columns either follow one physical lane link or cross from the first to the last vertex of a single covered run. -/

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

structure Arrow (x : Data) (sd : Bool) (τ : Params) (back : Bool) (a b : Loc) : Prop where
  left : a ∈ x.lane sd
  right : b ∈ x.lane sd
  lo : Exposed (x.lane sd) a
  hi : Exposed (x.lane sd) b
  lt : col τ back a < col τ back b
  best : ∀ v ∈ x.lane sd, Exposed (x.lane sd) v → col τ back a < col τ back v →
    col τ back b ≤ col τ back v

variable (srf : Surface x sd f τ T H)

include srf in
theorem Surface.arrow (ma : a ∈ x.lane sd) (mb : b ∈ x.lane sd)
    (adj : Adjacent (ClippedChain (reps x sd τ) ∅) (a.eval τ) (b.eval τ)) :
    Arrow x sd τ false a b ∧ Arrow x sd τ true b a := by
  have lo := (srf.in_reps ma).mp adj.1
  have hi := (srf.in_reps mb).mp adj.2.1
  refine ⟨⟨ma,mb,lo,hi,adj.2.2.1,fun _ m h => adj.2.2.2 _ ((srf.in_reps m).mpr h)⟩,
    ⟨mb,ma,hi,lo,neg_lt_neg adj.2.2.1,?_⟩⟩
  intro z m op lt
  simp only [col,axis,↓reduceIte,neg_lt_neg_iff,neg_le_neg_iff] at lt ⊢
  exact le_of_not_gt fun gt => lt.not_ge (adj.2.2.2 _ ((srf.in_reps m).mpr op) gt)

theorem Run.guards (run : Run x sd back τ f k a u v b) :
    Exposed (x.lane sd) a ∧ Exposed (x.lane sd) b := by
  constructor
  · exact .inr ⟨u,by cases back <;> [exact .inl run.first;exact .inr run.first],
      by rw [run.firstMark];exact Ne.symm run.left⟩
  exact .inr ⟨v,by cases back <;> [exact .inr run.last;exact .inl run.last],
    by rw [run.lastMark];exact Ne.symm run.right⟩

include srf
theorem Surface.col_inj (ma : a ∈ x.lane sd) (mb : b ∈ x.lane sd)
    (lt : col τ back a ≤ col τ back b) (ge : col τ back b ≤ col τ back a) : a = b := by
  apply Contact.lane_inj srf.lane ma mb
  have eq := le_antisymm lt ge
  cases back <;> simpa [col,axis] using eq

variable (step : Arrow x sd τ back a b)
include step

theorem Arrow.direct (adj : Pair (x.lane sd) back a u) (ok : Exposed (x.lane sd) u) : b = u := by
  apply srf.col_inj (back:=back) step.right adj.mem.2 (step.best _ adj.mem.2 ok (adj.lt srf))
  have lt := step.lt
  cases back <;> simp only [Pair,col,axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff,
    neg_le_neg_iff] at lt adj ⊢
  · exact (adj.eval srf.lane.chain.order).2.2.2 _ (srf.vertex step.right) lt
  exact le_of_not_gt fun bad => lt.not_ge
    ((adj.eval srf.lane.chain.order).2.2.2 _ (srf.vertex step.right) bad)

theorem Arrow.clear (cl : a.shortcut = none) : Pair (x.lane sd) back a b := by
  have pair : ∃ u, Pair (x.lane sd) back a u := by
    have lt := step.lt
    cases back <;> simp only [Pair,col,axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff] at lt ⊢
    · obtain ⟨mid,pre,post,e,_⟩ := srf.lane.pin.between srf.lane.chain step.left step.right lt
      cases mid with
      | nil => exact ⟨_,_,_,e⟩
      | cons v vs => exact ⟨v,_,vs ++ b::post,e⟩
    obtain ⟨mid,pre,post,e,_⟩ := srf.lane.pin.between srf.lane.chain step.right step.left lt
    rcases List.eq_nil_or_concat mid with rfl|⟨vs,v,rfl⟩
    · exact ⟨_,_,_,e⟩
    exact ⟨v,pre ++ b::vs,post,by simp [e,List.concat_eq_append]⟩
  obtain ⟨u,p⟩ := pair
  have ok : Exposed (x.lane sd) u := by
    by_cases c : u.shortcut = none
    · exact .inl c
    exact .inr ⟨a,by cases back <;> [exact .inr p;exact .inl p],by rw [cl];exact Ne.symm c⟩
  rw [step.direct srf p ok]
  exact p

theorem Arrow.advance (own : a.shortcut = some k.addr)
    (run : Run x sd back τ f k m u v n) :
    (a = v ∧ b = n) ∨ (a ≠ v ∧ b = v) := by
  by_cases eq : a = v
  · exact .inl ⟨eq,step.direct srf (eq.symm ▸ run.last) run.guards.2⟩
  have lt := lt_of_le_of_ne (run.range srf step.left own).2
    (fun e => eq (srf.col_inj step.left run.last.mem.1 e.le e.ge))
  have le := step.best v run.last.mem.1 run.exposed.2 lt
  have hb := (run.scope b step.right).mpr
    ⟨((run.scope _ step.left).mp own).1.trans step.lt,le.trans_lt (run.last.lt srf)⟩
  refine .inr ⟨eq,?_⟩
  exact (run.outside srf step.right hb step.hi).resolve_left fun e =>
    step.lt.not_ge (by rw [e];exact (run.range srf step.left own).1)

omit step in
theorem Surface.gap_of_arrow (step' : Arrow x sd τ false a b) : Gap x sd a b := by
  refine ⟨step'.left,step'.right,step'.lo,step'.hi,?_⟩
  cases own : a.shortcut with
  | none => exact .inl (step'.clear srf own)
  | some i =>
    obtain ⟨k,mk,rfl⟩ := srf.lane.pin.owner _ step'.left _ own
    obtain ⟨m,u,v,n,run⟩ := srf.run false mk
    rcases step'.advance srf own run with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · exact .inl run.last
    exact .inr ⟨_,rfl,run.lastMark⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
