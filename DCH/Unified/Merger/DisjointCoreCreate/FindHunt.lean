module
public import DCH.Unified.Merger.DisjointCoreCreate.FindAdvance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge Back
namespace Find

def Rise (a u v b : Loc) := MergerInit.rises (a.point,u.point) (v.point,b.point) = true

inductive Hunt (x : Data) (p q : Loc) : Loc → Loc → ℕ → Prop
  | hit {a u v b} (found : Partner x p q a u v b) : Hunt x p q u b 0
  | left {a u v b n} (inner : Consecutive (x.lane p.side) a u)
      (outer : Consecutive (x.lane q.side) v b) (fail : ¬ Rise a u v b)
      (which : cmp a.point v.point = .gt) (tail : Hunt x p q a b n) : Hunt x p q u b (n+1)
  | right {a u v b n} (inner : Consecutive (x.lane p.side) a u)
      (outer : Consecutive (x.lane q.side) v b) (fail : ¬ Rise a u v b)
      (which : cmp a.point v.point ≠ .gt) (tail : Hunt x p q u v n) : Hunt x p q u b (n+1)

variable {x : Data} {p q A U V B : Loc} {I J : Inputs} {t : Params}

structure Witness (x : Data) (p q A U V B : Loc) (t : Params) : Prop where
  pair : Partner x p q A U V B
  low : X t p ≤ X t A
  high : X t B ≤ X t q
  between : X t A < X t B
  overlap : X t V < X t U

theorem witness (pr : Projection x I J t) (e : (p,q) ∈ mixed x.hull) :
    ∃ A U V B, Witness x p q A U V B t := by
  obtain ⟨A,U,V,B,pair⟩ := pr.partner e
  obtain ⟨_,i,j,eq,ia,iu,jv,jb,_⟩ := pair.spec pr
  obtain ⟨l,r,_⟩ := mixed_mem e
  refine ⟨A,U,V,B,pair,(pr.le (pr.links l) (inAll pair.left.mem.1)).mp pair.low,
    (pr.le (inAll pair.right.mem.2) (pr.links r)).mp pair.high,?_,?_⟩
  · unfold X;rw [← ia,← jb];exact i.column.1.trans (by rw [eq];exact j.column.2)
  unfold X;rw [← jv,← iu];exact j.column.1.trans (by rw [← eq];exact i.column.2)

variable {a u v b : Loc}

theorem direction (pr : Projection x I J t) (z : Witness x p q A U V B t)
    (l : Consecutive (x.lane p.side) a u) (r : Consecutive (x.lane q.side) v b)
    (lo : X t A ≤ X t a) (hi : X t B ≤ X t b) (no : ¬ Rise a u v b) :
    (cmp a.point v.point = .gt ∧ X t A < X t a) ∨
      (cmp a.point v.point ≠ .gt ∧ X t B < X t b) := by
  have L := sorted pr p.side
  have R := sorted pr q.side
  have pair (ea : X t A = X t a) (eb : X t B = X t b) : False := by
    obtain rfl := unique L z.pair.left.mem.1 l.mem.1 ea
    obtain rfl := unique R z.pair.right.mem.2 r.mem.2 eb
    obtain rfl := unique L z.pair.left.mem.2 l.mem.2
      ((after_ L z.pair.left l.mem.2 (lt pr l)).antisymm (after_ L l z.pair.left.mem.2 (lt pr z.pair.left)))
    obtain rfl := unique R z.pair.right.mem.1 r.mem.1
      ((before R r z.pair.right.mem.1 (lt pr z.pair.right)).antisymm (before R z.pair.right r.mem.1 (lt pr r)))
    exact no z.pair.rise
  rw [test pr (inAll l.mem.1) (inAll r.mem.1)]
  rcases lt_or_ge (X t v) (X t a) with lt_|le
  · refine .inl ⟨lt_,lo.lt_of_ne fun e => ?_⟩
    have h := before R r z.pair.right.mem.2 (hi.lt_of_ne (pair e))
    exact (lt_.trans_le e.ge).not_ge (z.between.le.trans h)
  refine .inr ⟨mt (test pr (inAll l.mem.1) (inAll r.mem.1)).mp le.not_gt,hi.lt_of_ne fun e => ?_⟩
  have h := after_ L z.pair.left l.mem.1 (lo.lt_of_ne fun h => pair h e)
  obtain rfl := unique R z.pair.right.mem.2 r.mem.2 e
  exact z.overlap.not_ge (h.trans (le.trans (before R z.pair.right r.mem.1 (lt pr r))))

end Find
end DCH.Unified.Merger.DisjointCoreCreate
