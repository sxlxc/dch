module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Cursor
import Mathlib.Tactic

/-! Loaded cut runs in the walking direction. The ordered endpoints and proof of a supporting face are common to both ray directions. -/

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

structure Run (x : Data) (sd back : Bool) (τ : Params) (f : Heap) (k : Cut)
    (a u v b : Loc) : Prop where
  mem : k ∈ x.cuts sd
  first : Pair (x.lane sd) back a u
  last : Pair (x.lane sd) back v b
  firstMark : u.shortcut = some k.addr
  lastMark : v.shortcut = some k.addr
  left : a.shortcut ≠ some k.addr
  right : b.shortcut ≠ some k.addr
  ordered : col τ back u ≤ col τ back v
  scope : ∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔ col τ back w ∈ Ioo (col τ back a) (col τ back b)
  row : ∃ r, f.lookup k.addr = some r ∧ r 8 = .ptr (if back then b else a).cache ∧
    r 9 = .ptr (if back then a else b).cache

theorem Surface.run (s : Surface x sd f τ T H) (back : Bool) (mk : k ∈ x.cuts sd) :
    ∃ a u v b, Run x sd back τ f k a u v b := by
  obtain ⟨l,p,q,r,br,first,last,mp,mq,inv,_,le,_,read⟩ := s.cut_span mk
  cases back
  · exact ⟨l,p,q,r,mk,first,last,mp,mq,br.neLeft,br.neRight,le,inv,read⟩
  refine ⟨r,q,p,l,mk,last,first,mq,mp,br.neRight,br.neLeft,neg_le_neg le,?_,read⟩
  intro w m
  simp [col,axis,inv _ m,and_comm]

variable (srf : Surface x sd f τ T H) (run : Run x sd back τ f k a u v b)

include srf run
theorem Run.corners :
    axis back (cross τ back a u k).1 < col τ back u ∧
    col τ back v < axis back (cross τ back v b k).1 ∧
    axis back (cross τ back v b k).1 ≤ col τ back b ∧
    Across back T H (k.left.eval τ) (k.right.eval τ)
      (cross τ back a u k) (cross τ back v b k) := by
  cases back
  · obtain ⟨l,_,lt⟩ := srf.left_crossing run.first run.mem run.left run.firstMark
    obtain ⟨r,gt,le⟩ := srf.right_crossing run.last run.mem run.lastMark run.right
    exact ⟨lt,gt,le,l.extreme,r.extreme,(lt.trans_le run.ordered).le.trans gt.le,
      l.cut,r.cut,srf.cut_support run.mem⟩
  obtain ⟨l,lt,_⟩ := srf.right_crossing run.first run.mem run.firstMark run.left
  obtain ⟨r,le,gt⟩ := srf.left_crossing run.last run.mem run.right run.lastMark
  have ord : (v.eval τ).1 ≤ (u.eval τ).1 := neg_le_neg_iff.mp run.ordered
  exact ⟨neg_lt_neg lt,neg_lt_neg gt,neg_le_neg le,r.extreme,l.extreme,
    (gt.trans_le ord).le.trans lt.le,r.cut,l.cut,srf.cut_support run.mem⟩

theorem Run.entry (mark : Mark x sd back τ a P) :
    Across back T H ((if back then u else a).eval τ) ((if back then a else u).eval τ)
      P (cross τ back a u k) := by
  have side := mark.edge srf run.first
  cases back
  · exact srf.edge run.first side (.cut run.mem run.firstMark run.left)
  exact srf.edge run.first (.cut run.mem run.firstMark run.left) side

theorem Run.exit (cl : b.shortcut = none) :
    Across back T H ((if back then b else v).eval τ) ((if back then v else b).eval τ)
      (cross τ back v b k) (b.eval τ) := by
  cases back
  · exact srf.edge run.last (.cut run.mem run.lastMark run.right) (.clear cl)
  exact srf.edge run.last (.clear cl) (.cut run.mem run.lastMark run.right)

theorem Run.starts (adj : Pair (x.lane sd) back m n) (mark : Mark x sd back τ m P)
    (own : n.shortcut = some k.addr) : m = a ∧ n = u := by
  have ne := mark.different srf adj own
  obtain ⟨lo,hi⟩ := (run.scope _ adj.mem.2).mp own
  have miss := mt (run.scope _ adj.mem.1).mpr ne
  have le : col τ back m ≤ col τ back a :=
    le_of_not_gt (fun bad => miss ⟨bad,(adj.lt srf).trans hi⟩)
  have same : m = a := by
    cases back <;> simp only [Pair,col,axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff,
      neg_le_neg_iff] at adj lo le
    · have edge := adj.eval srf.lane.chain.order
      exact Contact.lane_inj srf.lane adj.mem.1 run.first.mem.1
        (le_antisymm le (le_of_not_gt fun bad => lo.not_ge
          (edge.2.2.2 _ (srf.vertex run.first.mem.1) bad)))
    have edge := adj.eval srf.lane.chain.order
    exact Contact.lane_inj srf.lane adj.mem.2 run.first.mem.1
      (le_antisymm (edge.2.2.2 _ (srf.vertex run.first.mem.1) lo) le)
  subst m
  exact ⟨rfl,adj.same srf run.first⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
