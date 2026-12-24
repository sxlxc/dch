module
public import DCH.Unified.Merger.DisjointCoreCreate.EventEdges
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

open MergerInit SymbolicCreate Bridge Set
namespace Anchors

structure Intersection (S T : Finset Point) (a u v b : Point) (z : ℝ) : Prop where
  inner : Adjacent (upperVertices S) a u
  outer : Adjacent (upperVertices T) v b
  first : z ∈ Ioo a.1 u.1
  second : z ∈ Ioo v.1 b.1
  heights : edgeHeight a u z = edgeHeight v b z

variable {S T : Finset Point} {a u v b : Point}

theorem hit (left : Adjacent (upperVertices S) a u) (right : Adjacent (upperVertices T) v b)
    (test : Rising a u v b ∨ Rising v b a u) :
    let m := homMeet a u v b
    Intersection S T a u v b (m.1/m.2.2) := by
  have l := left.2.2.1
  have r := right.2.2.1
  rw [rising_iff ⟨a,u⟩ ⟨v,b⟩ l r,rising_iff ⟨v,b⟩ ⟨a,u⟩ r l] at test
  have sym : abscissa ⟨v,b⟩ ⟨a,u⟩ = abscissa ⟨a,u⟩ ⟨v,b⟩ := by
    unfold abscissa;rw [← neg_div_neg_eq,neg_sub,neg_sub]
  rw [sym] at test
  obtain ⟨ne,lo,hi⟩ : edgeSlope a u ≠ edgeSlope v b ∧
      abscissa ⟨a,u⟩ ⟨v,b⟩ ∈ Ioo a.1 u.1 ∧ abscissa ⟨a,u⟩ ⟨v,b⟩ ∈ Ioo v.1 b.1 := by
    rcases test with ⟨h,i,j,k,l⟩|⟨h,i,j,k,l⟩
    · exact ⟨h.ne,⟨i,j⟩,k,l⟩
    exact ⟨h.ne',⟨k,l⟩,i,j⟩
  dsimp only
  rw [(meetFormula ⟨a,u⟩ ⟨v,b⟩ l r ne).2]
  refine ⟨left,right,lo,hi,?_⟩
  have eq : abscissa ⟨a,u⟩ ⟨v,b⟩ * (edgeSlope a u - edgeSlope v b) =
      (Overlay.Edge.mk v b).intercept - (Overlay.Edge.mk a u).intercept := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  dsimp only [Overlay.Edge.intercept] at eq
  unfold edgeHeight
  linarith

theorem geometry {x : Data} {I J : Inputs} {t : Params} {d : Bool} {p q r s : Loc}
    (z : Projection x I J t) (l : Consecutive (x.lane d) p q)
    (h : Consecutive (x.lane (!d)) r s)
    (test : rises (p.point,q.point) (r.point,s.point) ∨ rises (r.point,s.point) (p.point,q.point)) :
    Intersection (J.side d).toFinset (J.side (!d)).toFinset (p.eval t) (q.eval t)
      (r.eval t) (s.eval t) ((SymX.meet p.point q.point r.point s.point).evalX t) := by
  have a : InPool I.points (p.point,q.point) := ⟨z.pool _ (inAll l.mem.1),z.pool _ (inAll l.mem.2)⟩
  have b : InPool I.points (r.point,s.point) := ⟨z.pool _ (inAll h.mem.1),z.pool _ (inAll h.mem.2)⟩
  rw [rises_iff z.test a b,rises_iff z.test b a] at test
  exact hit (l.eval (z.chain d)) (h.eval (z.chain (!d))) test

end Anchors
end DCH.Unified.Merger.DisjointCoreCreate
