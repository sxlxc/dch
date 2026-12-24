module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

variable {xs ys : List Loc} {A B : ℝ → ℝ} {x y : ℝ} {a b c d l r : Loc} {n : ℕ}

structure Segment (e : Bool) (τ : Params) (xs : List Loc) (A : ℝ → ℝ) (a b : Loc) : Prop where
  left : a ∈ xs
  right : b ∈ xs
  width : col e τ a < col e τ b
  onEdge : ∀ z ∈ Set.Icc (col e τ a) (col e τ b), height e τ a b z = A z

/-- The part of a directed lane up to and including the edge containing y.
The last two locators name the actual line that must be reported. -/
inductive Trail (pick : Bool) (f : Heap) (e : Bool) (τ : Params) (xs : List Loc) (A : ℝ → ℝ)
    (y : ℝ) (l r : Loc) : Loc → Loc → ℕ → Prop
  | last (seg : Segment e τ xs A l r) (inside : col e τ l < y ∧ y < col e τ r) :
      Trail pick f e τ xs A y l r l r 0
  | step {a b c : Loc} {n : ℕ} (seg : Segment e τ xs A a b) (before : col e τ b < y)
      (hop : Link pick f e b c) (tail : Trail pick f e τ xs A y l r b c n) :
      Trail pick f e τ xs A y l r a b (n+1)

theorem Trail.segment (tr : Trail pick f east τ xs A y l r a b n) : Segment east τ xs A a b := by
  cases tr <;> assumption

theorem Trail.more (tr : Trail pick f east τ xs A y l r a b n) (lt : col east τ b < y) :
    ∃ c m, n = m+1 ∧ Link pick f east b c ∧ Trail pick f east τ xs A y l r b c m := by
  cases tr with
  | last _ span => exact (lt.asymm span.2).elim
  | step _ _ hop tl => exact ⟨_,_,rfl,hop,tl⟩

theorem Trail.endpoints (tr : Trail pick f east τ xs A y l r a b n) (le : y ≤ col east τ b) :
    a = l ∧ b = r ∧ n = 0 ∧ col east τ a < y ∧ y < col east τ b := by
  cases tr with
  | last _ span => exact ⟨rfl,rfl,rfl,span⟩
  | step _ lt _ _ => exact (lt.not_ge le).elim

theorem traverse {z : ℝ} (lo : height east τ c d x < height east τ a b x)
    (meet : height east τ c d y = height east τ a b y) (xy : x < y) (yz : y < z) :
    height east τ a b z < height east τ c d z := by
  have id : (y-x) * (height east τ c d z - height east τ a b z) =
      (z-y) * (height east τ a b x - height east τ c d x) +
      (z-x) * (height east τ c d y - height east τ a b y) := by
    cases east <;> simp only [height,axis,ite_true,Bool.false_eq_true,ite_false,edgeHeight] <;> ring
  rw [meet,sub_self,mul_zero,add_zero] at id
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr xy)).mp
    (id.symm ▸ mul_pos (sub_pos.mpr yz) (sub_pos.mpr lo)))

theorem crossed (ab : Segment east τ xs A a b) (cd : Segment east τ ys B c d)
    (p : col east τ a < y ∧ y < col east τ b)
    (q : col east τ c < y ∧ y < col east τ d)
    (xy : x < y) (gt : ∀ z ∈ Set.Ioo x y, B z < A z) (eq : A y = B y) :
    ∀ z, y < z → height east τ a b z < height east τ c d z := by
  let m := max x (max (col east τ a) (col east τ c))
  obtain ⟨u,h,k⟩ := exists_between (show m < y from max_lt xy (max_lt p.1 q.1))
  obtain ⟨xu,au,cu⟩ := (show x < u ∧ col east τ a < u ∧ col east τ c < u by
    simpa [m,max_lt_iff] using h)
  intro z hz
  apply traverse (x:=u) _ _ k hz
  · rw [ab.onEdge _ ⟨au.le,(k.trans p.2).le⟩,cd.onEdge _ ⟨cu.le,(k.trans q.2).le⟩]
    exact gt u ⟨xu,k⟩
  rw [ab.onEdge _ ⟨p.1.le,p.2.le⟩,cd.onEdge _ ⟨q.1.le,q.2.le⟩,eq]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
