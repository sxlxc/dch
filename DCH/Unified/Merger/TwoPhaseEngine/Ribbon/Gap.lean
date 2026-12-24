module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Walk
import Mathlib.Tactic

/-! An indexed pair consists of immediate raw neighbors or of two positions in one marked run. The outer marks of a run are always readable. -/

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

def Exposed (lane : List Loc) (a : Loc) :=
  a.shortcut = none ∨ ∃ u, (Consecutive lane a u ∨ Consecutive lane u a) ∧ u.shortcut ≠ a.shortcut

structure Gap (x : Data) (sd : Bool) (a b : Loc) : Prop where
  left : a ∈ x.lane sd
  right : b ∈ x.lane sd
  lo : Exposed (x.lane sd) a
  hi : Exposed (x.lane sd) b
  link : Consecutive (x.lane sd) a b ∨ ∃ i, a.shortcut = some i ∧ b.shortcut = some i

theorem Surface.read (srf : Surface x sd f τ T H) (m : a ∈ x.lane sd)
    (_open_ : Exposed (x.lane sd) a) :
    ∃ row, f.lookup a.addr = some row ∧ row 7 = JoinDelete.optPtr a.shortcut := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem m
  obtain ⟨row,rd,_,_,_,sc⟩ := srf.lane.pin.links pre a post eq
  refine ⟨row,rd,?_⟩
  rcases _open_ with cl|⟨u,adj,ne⟩
  · exact sc.clear cl
  rcases adj with p|p
  · exact (sc.right srf.unique p).resolve_right (fun h => ne h.2.2)
  exact (sc.left srf.unique p).resolve_right (fun h => ne h.2.2)

structure Start (x : Data) (sd back : Bool) (τ : Params) (p : Point) (a b : Loc) : Prop where
  near : a ∈ x.lane sd
  far : b ∈ x.lane sd
  read : Exposed (x.lane sd) a
  link : Pair (x.lane sd) back a b ∨ ∃ i, a.shortcut = some i ∧ b.shortcut = some i
  le : col τ back a ≤ axis back p.1
  ge : axis back p.1 ≤ col τ back b

theorem Gap.start (gap : Gap x sd a b) (back : Bool)
    (bounds : P.1 ∈ Icc (a.eval τ).1 (b.eval τ).1) :
    Start x sd back τ P (if back then b else a) (if back then a else b) := by
  cases back
  · exact ⟨gap.left,gap.right,gap.lo,gap.link,bounds.1,bounds.2⟩
  refine ⟨gap.right,gap.left,gap.hi,?_,neg_le_neg bounds.2,neg_le_neg bounds.1⟩
  rcases gap.link with pr|⟨i,m,n⟩
  · exact .inl pr
  exact .inr ⟨_,n,m⟩

theorem Start.bound (srf : Surface x sd f τ T H) (init : Start x sd back τ P m n)
    (own : m.shortcut = some k.addr) (run : Run x sd back τ f k a u v b) :
    axis back (cross τ back a u k).1 < axis back P.1 ∧ axis back P.1 ≤ col τ back b := by
  obtain ⟨l,r⟩ := (run.scope m init.near).mp own
  have ge : col τ back u ≤ col τ back m := by
    have lim := run.first
    cases back <;> simp only [Pair,col,axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff,
      neg_le_neg_iff] at l lim ⊢
    · exact (lim.eval srf.lane.chain.order).2.2.2 _ (srf.vertex init.near) l
    exact le_of_not_gt fun bad => l.not_ge
      ((lim.eval srf.lane.chain.order).2.2.2 _ (srf.vertex init.near) bad)
  refine ⟨(run.corners srf).1.trans_le (ge.trans init.le),init.ge.trans ?_⟩
  rcases init.link with pr|⟨i,hi,hj⟩
  · cases back <;> simp only [Pair,col,axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff,
      neg_le_neg_iff] at r pr ⊢
    · exact (pr.eval srf.lane.chain.order).2.2.2 _ (srf.vertex run.last.mem.2) r
    exact le_of_not_gt fun bad => r.not_ge
      ((pr.eval srf.lane.chain.order).2.2.2 _ (srf.vertex run.last.mem.2) bad)
  exact ((run.scope _ init.far).mp (hj.trans (hi.symm.trans own))).2.le

theorem Probe.below_start (probe : Probe x sd f τ cert j₀ back) (m : P ∈ ClippedChain T H)
    (before : axis back P.1 ≤ axis back cert.origin.1) : Below back cert τ j₀ P := by
  intro side
  have eq : P.1 = cert.origin.1 := by
    have h := le_antisymm before side
    cases back <;> simpa [axis] using h
  rw [←extreme_height P m,eq]
  exact origin_above probe.setup.edge probe.setup.origin

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
