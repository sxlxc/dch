module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Reps
import Mathlib.Tactic

/-! Charge a marked representative to its own virtual corner. All other vertices covered by the same cut lie farther in the direction of the run. -/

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

variable {cut : Shortcut}

structure Token (x : Data) (sd : Bool) (τ : Params) (T : Finset Point) (H : Finset Shortcut)
    (cut : Shortcut) (back : Bool) (P Q : Point) : Prop where
  mem : cut ∈ x.family τ sd
  mark : P ∈ reps x sd τ
  above : cut.height P.1 < P.2
  inside : P.1 ∈ cut.extent (upperClosure T)
  edge : Q.1 ∈ cut.extent (upperClosure T)
  corner : Q ∈ ClippedChain T H
  strict : axis back Q.1 < axis back P.1
  first : ∀ Z ∈ reps x sd τ, cut.height Z.1 < Z.2 → axis back P.1 ≤ axis back Z.1

theorem Run.token (srf : Surface x sd f τ T H) (run : Run x sd back τ f k a u v b) :
    Token x sd τ T H ⟨k.left.eval τ,k.right.eval τ,srf.valid k run.mem⟩ back
      (u.eval τ) (cross τ back a u k) := by
  let t : Shortcut := ⟨k.left.eval τ,k.right.eval τ,srf.valid k run.mem⟩
  obtain ⟨ev,mt⟩ := srf.cut_eval run.mem
  have lt : t.height (u.eval τ).1 < (u.eval τ).2 :=
    (shortcut_height_eq t _).trans_lt ((srf.above run.mem run.first.mem.2).mp run.firstMark)
  obtain ⟨low,_,_,face⟩ := run.corners srf
  have eq : (cross τ back a u k).2 = t.height (cross τ back a u k).1 ∧
      cross τ back a u k ∈ ClippedChain T H := by
    cases back <;> simp only [Across,Bool.false_eq_true,↓reduceIte] at face
    · exact ⟨face.first.trans (shortcut_height_eq t _).symm,face.left⟩
    exact ⟨face.last.trans (shortcut_height_eq t _).symm,face.right⟩
  refine ⟨mt,mem_reps.mpr ⟨_,run.first.mem.2,run.exposed.1,rfl⟩,lt,?_,?_,eq.2,low,?_⟩
  · obtain ⟨y,le,hit⟩ := (srf.vertex run.first.mem.2).1
    exact ⟨_,lt.le.trans le,hit⟩
  · change ((cross τ back a u k).1,t.height (cross τ back a u k).1) ∈ upperClosure T
    rw [←eq.1]
    exact (mem_clippedRegion.mp eq.2.1).1
  intro Z hit above
  obtain ⟨w,m,_,rfl⟩ := mem_reps.mp hit
  exact (run.range srf m ((srf.owners _ m _ run.mem).mpr ⟨_,ev,above⟩)).1

theorem Surface.ticket (srf : Surface x sd f τ T H) (m : P ∈ reps x sd τ) :
    P ∈ ClippedChain T H ∨ ∃ k back Q, Token x sd τ T H k back P Q := by
  obtain ⟨w,mw,e,rfl⟩ := mem_reps.mp m
  cases own : w.shortcut with
  | none => exact .inl ((srf.clear_iff mw).mpr own)
  | some i =>
    obtain ⟨k,mk,rfl⟩ := srf.lane.pin.owner _ mw _ own
    obtain ⟨l,u,v,r,run⟩ := srf.run false mk
    right
    rcases run.outside srf mw own e with h|h
    · rw [h]
      exact ⟨_,_,_,run.token srf⟩
    have rev : Run x sd true τ f k r v u l := by
      refine ⟨mk,run.last,run.first,run.lastMark,run.firstMark,run.right,run.left,
        neg_le_neg run.ordered,?_,run.row⟩
      intro z mz
      simp [run.scope _ mz,col,axis,and_comm]
    rw [h]
    exact ⟨_,_,_,rev.token srf⟩

theorem Token.unique (srf : Surface x sd f τ T H) {Y Z : Point} {d : Bool}
    (p : Token x sd τ T H cut back P Q) (y : Token x sd τ T H cut d Y Z)
    (same : back = d ∨ Q = Z) : P = Y := by
  have dir : back = d := by
    rcases same with eq|rfl
    · exact eq
    have l := p.first _ y.mark y.above
    have r := y.first _ p.mark p.above
    have a := p.strict
    have b := y.strict
    cases back <;> cases d <;> simp [axis] at l r a b ⊢ <;> linarith
  subst d
  have h := le_antisymm (p.first _ y.mark y.above) (y.first _ p.mark p.above)
  obtain ⟨v,mv,_,rfl⟩ := mem_reps.mp p.mark
  obtain ⟨u,mu,_,rfl⟩ := mem_reps.mp y.mark
  have eq : (v.eval τ).1 = (u.eval τ).1 := by cases back <;> simpa [axis] using h
  exact congrArg (Loc.eval τ) (Contact.lane_inj srf.lane mv mu eq)

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
