module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedCommit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open TieBookWrapper (Heap)
open scoped Classical


/-- A ray records the particular edge, shortcut, or extremal vertex it reached. -/
inductive RayHit (x : Data) (sd : Bool) : Loc → Option Loc → Option ℕ → Prop
  | edge {a b} (adj : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b) :
      RayHit x sd a (some b) none
  | cut {c} (m : c ∈ x.cuts sd) : RayHit x sd c.left (some c.right) (some c.addr)
  | wall {v} (extreme : (x.lane sd).head? = some v ∨ (x.lane sd).getLast? = some v) :
      RayHit x sd v none none

def RayData (x : Data) (sd : Bool) (e : BoundRec) :=
  ∀ l ∈ e.line, ∃ a, l.hitA = some a ∧ RayHit x sd a l.hitB l.route

theorem RayHit.wall_mem {x : Data} {sd : Bool} {a b rt} (hit : RayHit x sd a b rt)
    (l : Line) : WallOn x sd (Scan.record l a b rt) := by
  cases hit with
  | edge | cut => simp [WallOn, Scan.record]
  | wall ext =>
    intro _ u mu
    obtain rfl := Option.some.inj (show some a = some u from mu)
    exact ext.elim List.mem_of_head? List.mem_of_getLast?

def meetPt (a b c d : Point) : Point :=
  let m := homMeet a b c d; (m.1 / m.2.2, m.2.1 / m.2.2)

def CutResult {S T : Finset Point} {H : Finset Shortcut} (x : Data) (sd back : Bool) (τ : Params)
    (c : PointCertificate S T H) (j : ColumnRay.Shot) (far : Loc) (t : State) : Prop :=
  RayRegs t j ∧
  ((∃ a b rt, HitRegs t a b rt ∧
      Scan.Contact τ (if back then c.left else c.right) a b j.line ∧
      (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧
      RayHit x sd a b rt) ∨
   (LoopRegs t far ∧
      lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (far.eval τ).1 <
        roof (UpperChain (discretize T H)) (far.eval τ).1))

def CutLoaded (s : State) (a u₁ u₂ b : Loc) (k : Cut) : Prop :=
  s.reg (port 21) = .ptr a.addr ∧ s.reg (port 22) = .ptr u₁.addr ∧ s.reg (port 23) = .ptr u₂.addr ∧
  s.reg (port 24) = .ptr b.addr ∧ s.reg (port 25) = .ptr k.addr

theorem CutLoaded.keep {s t : State} {a u₁ u₂ b : Loc} {k : Cut} (h : CutLoaded s a u₁ u₂ b k) (kh : KeepHigh s t) :
    CutLoaded t a u₁ u₂ b k :=
  ⟨(kh.2.2 21 (by decide)).trans h.1, (kh.2.2 22 (by decide)).trans h.2.1, (kh.2.2 23 (by decide)).trans h.2.2.1,
   (kh.2.2 24 (by decide)).trans h.2.2.2.1, (kh.2.2 25 (by decide)).trans h.2.2.2.2⟩

def testCutNear (r1 r2 : Fin 32) (back : Bool) (hit next : Machine) : Machine :=
  .seq (port 27) (checkCornerX r1 r2 back)
    (ifEq (port 14) (port 31) next
      (.seq (port 27) (checkCornerSide r1 r2) (ifEq (port 14) (port 31) next hit)))

def testCut (back : Bool) : Machine :=
  if back then
    testCutNear 23 24 true ((setEdgeStep 23 24).toRoutine (port 27))
      (testCutNear 21 22 true (setCutStep.toRoutine (port 27))
        (.seq (port 27) (checkOrient 21)
          (ifEq (port 14) (port 31) ((setCurStep 21).toRoutine (port 27)) ((setEdgeStep 21 22).toRoutine (port 27)))))
  else
    testCutNear 21 22 false ((setEdgeStep 21 22).toRoutine (port 27))
      (testCutNear 23 24 false (setCutStep.toRoutine (port 27))
        (.seq (port 27) (checkOrient 24)
          (ifEq (port 14) (port 31) ((setCurStep 24).toRoutine (port 27)) ((setEdgeStep 23 24).toRoutine (port 27)))))

def nearFee (back : Bool) (kH kN : ℕ) := cornerXFee back + cornerSideFee + max kH kN + 8
def cutTailFee := orientFee + 14
def cutFee (back : Bool) := cornerXFee back + cornerSideFee + (cornerXFee back + cornerSideFee + cutTailFee + 8) + 8

theorem testCutNear_runs {s : State} {f : Heap} {x : Data} {sd back : Bool} {τ : Params}
    {j : ColumnRay.Shot} {u₁ u₂ : Loc} {k : Cut} {r1 r2 : Fin 32} {hit next : Machine}
    {kH kN : ℕ} {P : State → Prop}
    (h1 : 16 ≤ r1.val) (h2 : 16 ≤ r2.val) (rr : RayRegs s j)
    (hp1 : s.reg (port r1) = .ptr u₁.addr) (hp2 : s.reg (port r2) = .ptr u₂.addr) (hk : s.reg (port 25) = .ptr k.addr)
    (l1 : ∃ r, f.lookup u₁.addr = some r ∧ r 2 = .ptr u₁.cache) (l2 : ∃ r, f.lookup u₂.addr = some r ∧ r 2 = .ptr u₂.cache)
    (lk : ∃ r, f.lookup k.addr = some r ∧ r 0 = .ptr k.left.cache ∧ r 1 = .ptr k.right.cache)
    (ends : Refine.Ends f j.line) (c1 : SymbolicApply.TaggedPointRow f u₁.cache u₁.point) (c2 : SymbolicApply.TaggedPointRow f u₂.cache u₂.point)
    (cl : SymbolicApply.TaggedPointRow f k.left.cache k.left.point) (cr : SymbolicApply.TaggedPointRow f k.right.cache k.right.point)
    (mu1 : u₁ ∈ x.lane sd) (mu2 : u₂ ∈ x.lane sd) (mk : k ∈ x.cuts sd) (hab : (j.line.a.eval τ).1 < (j.line.b.eval τ).1)
    (sg : ClippedSigns f x sd τ) (nz : (homMeet (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).2.2 ≠ 0) (sub : CertRefine.Seed.Contains f s.heap)
    (hHit : ∀ u, KeepHigh s u → (if back then (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1 ≤ ((DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).eval τ).1
       else ((DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).eval τ).1 ≤ (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1) →
      (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).2 ≤ lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1 →
      ∃ t, hit.Runs u t kH u.size ∧ t.heap = u.heap ∧ saved t = saved u ∧ P t)
    (hNext : ∀ u, KeepHigh s u → ((if back then ((DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).eval τ).1 < (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1
        else (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1 < ((DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).eval τ).1) ∨
       lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1 < (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).2) →
      ∃ t, next.Runs u t kN u.size ∧ t.heap = u.heap ∧ saved t = saved u ∧ P t) :
    ∃ t, (testCutNear r1 r2 back hit next).Runs s t (nearFee back kH kN) s.size ∧
      t.heap = s.heap ∧ saved t = saved s ∧ P t := by
  have co : Access.Cache f (DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b) := by cases back <;> [exact ends.2; exact ends.1]
  obtain ⟨u, rX, khU, bX⟩ := checkCornerX_runs (d := j.line) h1 h2 rr.2.1 rr.2.2.1 hp1 hp2 hk l1 l2 lk c1 c2 cl cr (Refine.cache_tag co) sub
  have hx := sg.meetX_iff co mu1 mu2 mk nz back; have szU : u.size = s.size := by simp [Store.size, khU.1]
  cases eX : Shadow.accepts back (decidePred polyMeetXVsPt ![u₁.point, u₂.point, k.left.point, k.right.point, (DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).point])
  · have hlt : if back then ((DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).eval τ).1 < (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1
               else (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1 < ((DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).eval τ).1 := by
      have hne : ¬ _ := fun h => by have := hx.mpr h; rw [eX] at this; cases this
      cases back <;> simp only [↓reduceIte, Bool.false_eq_true, meetPt] at hne ⊢ <;> exact lt_of_not_ge hne
    obtain ⟨t, rN, ht, st, pt⟩ := hNext u khU (.inl hlt)
    have eqNil : u.reg (port 14) = u.reg (port 31) := by rw [bX, eX, khU.2.2 31 (by decide), rr.2.2.2]; rfl
    exact ⟨t, (Routine.seq_runs (port 27) rX (ifEq_true eqNil rN)).mono (by unfold nearFee; omega)
      (max_le le_rfl (by rw [szU]; exact max_le le_rfl le_rfl)), ht.trans khU.1, st.trans khU.2.1, pt⟩
  · have hle := hx.mp eX
    have neNil : u.reg (port 14) ≠ u.reg (port 31) := by rw [bX, eX, khU.2.2 31 (by decide), rr.2.2.2]; decide
    obtain ⟨v, rS, khV, bS⟩ := checkCornerSide_runs (d := j.line) h1 h2 ((khU.2.2 17 (by decide)).trans rr.2.1)
      ((khU.2.2 18 (by decide)).trans rr.2.2.1) ((khU.2.2 r1 h1).trans hp1) ((khU.2.2 r2 h2).trans hp2)
      ((khU.2.2 25 (by decide)).trans hk) l1 l2 lk (Refine.cache_tag ends.1) (Refine.cache_tag ends.2) c1 c2 cl cr (khU.1.symm ▸ sub)
    have khSV := khU.trans khV; have hs := sg.side_iff ends hab mu1 mu2 mk nz
    cases eS : Shadow.accepts true (decidePred polySideOfMeet ![j.line.a.point, j.line.b.point, u₁.point, u₂.point, k.left.point, k.right.point])
    · have hgt : lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).1 <
          (meetPt (u₁.eval τ) (u₂.eval τ) (k.left.eval τ) (k.right.eval τ)).2 :=
        lt_of_not_ge fun h => by have := hs.mpr h; rw [eS] at this; cases this
      obtain ⟨t, rN, ht, st, pt⟩ := hNext v khSV (.inr hgt)
      have eqN : v.reg (port 14) = v.reg (port 31) := by rw [bS, eS, khSV.2.2 31 (by decide), rr.2.2.2]; rfl
      have inner := (Routine.seq_runs (port 27) rS (ifEq_true (Q := hit) eqN rN)).mono le_rfl (by simp [Store.size, khV.1] : max _ (max _ _) ≤ u.size)
      exact ⟨t, (Routine.seq_runs (port 27) rX (ifEq_false (P := next) neNil inner)).mono (by unfold nearFee; omega)
        (by simp [Store.size, khU.1]), ht.trans khSV.1, st.trans khSV.2.1, pt⟩
    · have hleS := hs.mp eS
      obtain ⟨t, rH, ht, st, pt⟩ := hHit v khSV hle hleS
      have neN : v.reg (port 14) ≠ v.reg (port 31) := by rw [bS, eS, khSV.2.2 31 (by decide), rr.2.2.2]; decide
      have inner := (Routine.seq_runs (port 27) rS (ifEq_false (P := next) neN rH)).mono le_rfl (by simp [Store.size, khV.1] : max _ (max _ _) ≤ u.size)
      exact ⟨t, (Routine.seq_runs (port 27) rX (ifEq_false (P := next) neNil inner)).mono (by unfold nearFee; omega)
        (by simp [Store.size, khU.1]), ht.trans khSV.1, st.trans khSV.2.1, pt⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
