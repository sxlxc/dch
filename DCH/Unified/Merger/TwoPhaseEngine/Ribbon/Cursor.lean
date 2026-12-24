module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Orient
import Mathlib.Tactic

/-! A cursor can stand on a clear vertex or at the virtual exit just before a different marked run. -/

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

def Pair (lane : List Loc) (back : Bool) (u v : Loc) :=
  if back then Consecutive lane v u else Consecutive lane u v

def cross (τ : Params) (back : Bool) (u v : Loc) (k : Cut) : Point :=
  if back then meet τ v u k else meet τ u v k

def col (τ : Params) (back : Bool) (v : Loc) := axis back (v.eval τ).1

theorem Pair.mem (pr : Pair (x.lane sd) back u v) : u ∈ x.lane sd ∧ v ∈ x.lane sd := by
  cases back <;> simp only [Pair,↓reduceIte,Bool.false_eq_true] at pr
  · exact pr.mem
  exact pr.mem.symm

theorem Pair.lt (pr : Pair (x.lane sd) back u v) (s : Surface x sd f τ T H) :
    col τ back u < col τ back v := by
  cases back <;> simp only [Pair,col,axis,↓reduceIte,Bool.false_eq_true,neg_lt_neg_iff] at pr ⊢ <;>
    exact (pr.eval s.lane.chain.order).2.2.1

private theorem unique (s : Surface x sd f τ T H)
    (p : Consecutive (x.lane sd) u v) (q : Consecutive (x.lane sd) u w) : v = w := by
  have a := p.eval s.lane.chain.order
  have b := q.eval s.lane.chain.order
  exact Contact.lane_inj s.lane p.mem.2 q.mem.2
    (le_antisymm (a.2.2.2 _ b.2.1 b.2.2.1) (b.2.2.2 _ a.2.1 a.2.2.1))

theorem Pair.same (s : Surface x sd f τ T H)
    (p : Pair (x.lane sd) back u v) (q : Pair (x.lane sd) back u w) : v = w := by
  cases back
  · exact unique s p q
  change Consecutive _ v u at p
  change Consecutive _ w u at q
  have a := p.eval s.lane.chain.order
  have b := q.eval s.lane.chain.order
  exact Contact.lane_inj s.lane p.mem.1 q.mem.1 (le_antisymm
    (le_of_not_gt fun bad => a.2.2.1.not_ge (b.2.2.2 _ a.1 bad))
    (le_of_not_gt fun bad => b.2.2.1.not_ge (a.2.2.2 _ b.1 bad)))

inductive Mark (x : Data) (sd back : Bool) (τ : Params) (u : Loc) : Point → Prop
  | clear (mu : u ∈ x.lane sd) (cl : u.shortcut = none) : Mark x sd back τ u (u.eval τ)
  | between {k : Cut} {v : Loc} (adj : Pair (x.lane sd) back u v)
      (mem : k ∈ x.cuts sd) (own : u.shortcut = some k.addr)
      (ne : v.shortcut ≠ some k.addr) (marked : v.shortcut ≠ none) :
      Mark x sd back τ u (cross τ back u v k)

theorem Mark.mem (mark : Mark x sd back τ u P) : u ∈ x.lane sd := by
  cases mark with
  | clear mu _ => exact mu
  | between adj _ _ _ _ => exact adj.mem.1

theorem Mark.vertex (s : Surface x sd f τ T H) (mark : Mark x sd back τ u P) :
    P ∈ ClippedChain T H ∧ col τ back u ≤ axis back P.1 := by
  cases mark with
  | clear mu cl => exact ⟨(s.clear_iff mu).mpr cl,le_rfl⟩
  | between adj mem own ne _ =>
    cases back
    · obtain ⟨h,l,_⟩ := s.right_crossing adj mem own ne
      exact ⟨h.extreme,l.le⟩
    obtain ⟨h,_,r⟩ := s.left_crossing adj mem ne own
    exact ⟨h.extreme,neg_le_neg r.le⟩

theorem Mark.before (s : Surface x sd f τ T H) (mark : Mark x sd back τ u P)
    (p : Pair (x.lane sd) back u v) : axis back P.1 ≤ col τ back v := by
  cases mark with
  | clear mu cl => exact (p.lt s).le
  | between adj mem own ne _ =>
    obtain rfl := p.same s adj
    cases back
    · exact (s.right_crossing adj mem own ne).2.2
    exact neg_le_neg (s.left_crossing adj mem ne own).2.1

theorem Mark.edge (s : Surface x sd f τ T H) (mark : Mark x sd back τ u P)
    (p : Pair (x.lane sd) back u v) :
    if back then East x sd τ v u P else West x sd τ u v P := by
  cases mark with
  | clear _ cl => cases back <;> exact .clear cl
  | between adj mem own ne _ =>
    obtain rfl := p.same s adj
    cases back <;> exact .cut mem own ne

theorem Mark.different (s : Surface x sd f τ T H) (mark : Mark x sd back τ u P)
    (p : Pair (x.lane sd) back u v) (own : v.shortcut = some k.addr) :
    u.shortcut ≠ some k.addr := by
  cases mark with
  | clear _ cl => simp [cl]
  | between adj _ cu ne _ =>
    obtain rfl := p.same s adj
    exact fun bad => ne (own.trans (bad.symm.trans cu))

def Positioned (x : Data) (sd back : Bool) (τ : Params) (cert : PointCertificate S T H)
    (j : ColumnRay.Shot) (u : Loc) (P : Point) :=
  Mark x sd back τ u P ∧ Below back cert τ j P ∧
    (axis back cert.origin.1 ≤ axis back P.1 ∨
      ∃ v, Pair (x.lane sd) back u v ∧ u.shortcut ≠ none ∧
        axis back cert.origin.1 ≤ col τ back v)

def Advance (x : Data) (sd back : Bool) (τ : Params) (cert : PointCertificate S T H)
    (j : ColumnRay.Shot) (more : Loc → Point → Prop) (t : State) :=
  ∃ u P, LoopRegs t u ∧ Positioned x sd back τ cert j u P ∧ more u P


end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
