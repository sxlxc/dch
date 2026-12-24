module
public import DCH.Unified.Merger.DisjointCoreCreate.RayRoute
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

open Bridge SymbolicCreate Archive Anchors

/-- Equality records do not retain unused exit pointers. A one-point exit
is a terminal wall of the opposite lane. -/
structure CleanBound (vs : List Loc) (e : BoundRec) : Prop where
  bare : e.kind = .equality → ∀ l ∈ e.line,
    l.hitA = none ∧ l.hitB = none ∧ l.route = none
  terminal : e.kind = .established → ∀ l ∈ e.line, l.hitB = none →
    ∀ a ∈ l.hitA, vs.head? = some a ∨ vs.getLast? = some a

def Boundaries (x : Data) : Prop :=
  ∀ d, ∀ z ∈ x.archive d, ∀ e ∈ [z.lo,z.hi], CleanBound (x.lane (!d)) e

namespace Back

def Straddle (hi : Bool) (a z b : ℝ) :=
  if hi then a ≤ z ∧ z < b else a < z ∧ z ≤ b

structure Spec (I : Inputs) (x : Data) (d hi : Bool) (z : SymX) (out : EndSpec) (p : Loc) : Prop where
  mem : out.on x
  initial : out.kind = .established →
    (∃ m ∈ MergerInit.greedy none (MergerInit.Ray.stream I d), m.origin = z) ∧
    ∃ a, out.hitA = some a ∧ a ∈ x.lane (!d) ∧ ∀ v ∈ out.hitB, Consecutive (x.lane (!d)) a v
  kind : out.kind = .equality ∨ out.kind = .established
  correct : ∀ {J t}, Projection x I J t →
    Good I d t (J.side d).toFinset (J.side (!d)).toFinset (z.evalX t) hi out
  split : ∃ q, Consecutive (x.lane d) p q ∧ out.vertex = endpoint hi p q ∧ ∀ {J t}, Projection x I J t →
    Straddle hi (X t p) (z.evalX t) (X t q)
  clean : ∀ i j, CleanBound (x.lane (!d)) (out.data i j)

def Tracks (t : Params) (x : Data) (d : Bool) (l r : Word) (z : ℝ) (n : ℕ) :=
  ∃ i j, Cursor t (x.lane d) l z i ∧ Cursor t (x.lane (!d)) r z j ∧ i+j = n

variable {t : Params} {I J : Inputs} {x : Data} {d hi : Bool} {p q r v : Loc}
  {l w : Word} {z y : ℝ} {n : ℕ}

theorem Tracks.lower (a : Tracks t x d l w z n) (le : y ≤ z) : Tracks t x d l w y n := by
  obtain ⟨_,_,u,b,k⟩ := a
  exact ⟨_,_,u.lower le,b.lower le,k⟩

theorem point_spec (I : Inputs) (hi : Bool) (e : Consecutive (x.lane d) p q)
    {m : MergerInit.Marker} {a : Loc} {b : Option Loc}
    (mem : m ∈ MergerInit.greedy none (MergerInit.Ray.stream I d))
    (orig : m.origin = .point (endpoint hi p q).point)
    (col : (if hi then m.left else m.right) = exitColumn p q a b)
    (ma : a ∈ x.lane (!d)) (mb : ∀ v ∈ b, Consecutive (x.lane (!d)) a v)
    (wall : b = none → (x.lane (!d)).head? = some a ∨ (x.lane (!d)).getLast? = some a) :
    Spec I x d hi (.point (endpoint hi p q).point) (pointSpec hi p q (some a) b) p := by
  refine ⟨⟨?_,inAll e.mem.1,inAll e.mem.2,by simpa [pointSpec] using inAll ma,
    fun v hv => inAll (mb v hv).mem.2⟩,fun _ => ⟨⟨_,mem,orig⟩,_,rfl,ma,mb⟩,
    .inr rfl,fun pr => point_good hi (e.eval (pr.chain d)) mem orig col,
    ⟨q,e,rfl,fun pr => ?_⟩,?_⟩
  · cases hi
    · exact inAll e.mem.2
    exact inAll e.mem.1
  · have lt := (e.eval (pr.chain d)).2.2.1
    cases hi
    · exact ⟨lt,le_rfl⟩
    exact ⟨le_rfl,lt⟩
  intro i j
  constructor
  · intro eq;contradiction
  simpa [pointSpec,EndSpec.data] using wall

theorem meet_spec (I : Inputs) (hi : Bool) (a : Consecutive (x.lane d) p q)
    (b : Consecutive (x.lane (!d)) v r)
    (test : MergerInit.rises (p.point,q.point) (v.point,r.point) ∨
      MergerInit.rises (v.point,r.point) (p.point,q.point)) :
    Spec I x d hi (.meet p.point q.point v.point r.point) (meetSpec hi p q v r) p := by
  refine ⟨⟨?_,inAll b.mem.1,inAll b.mem.2,by simp [meetSpec],by simp [meetSpec]⟩,by simp [meetSpec],.inl rfl,fun pr => meet_good hi (geometry pr a b test),
    ⟨q,a,rfl,fun pr => ?_⟩,?_⟩
  · cases hi
    · exact inAll a.mem.2
    exact inAll a.mem.1
  · have lt := (geometry pr a b test).first
    cases hi
    · exact ⟨lt.1,lt.2.le⟩
    exact ⟨lt.1.le,lt.2⟩
  intro i j
  constructor <;> simp [meetSpec,EndSpec.data]

end Back
end DCH.Unified.Merger.DisjointCoreCreate
