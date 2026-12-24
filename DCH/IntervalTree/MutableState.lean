module

public import DCH.IntervalTree.LineEdit
public import DCH.IntervalTree.MaintainedQuery
import Mathlib.Tactic

/-! Address-indexed epoch state. The empty state and every endpoint
addition carry both the resident heap representation and the exact node
fields used by line membership checks. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Cslib.Algorithms.Lean Kinetic Set
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

structure Mutable (H : Type) extends State H where
  extents : Addressed.Extents

def Mutable.Valid (m : Mutable H) := ∀ z ∈ m.endpoints.root.sites, m.extents z.addr=z

def start (hp : VerticalHeap H D) : Mutable H := ⟨⟨Addressed.empty,BucketMemory.empty hp,fun _ => (0,0)⟩,fun u => ⟨u,0,0,0⟩⟩

theorem start_rep {j} (hj : 256≤j) (hp : VerticalHeap H D) (point : ℕ → Point) :
    (start hp).Valid ∧ Rep j hp point ∅ (fun _ => ∅) (start hp).toState := by
  have clear (i : ℕ) : (start hp).db.links.canonical.owner i=none := rfl
  exact ⟨by intro z impossible; contradiction,
    Addressed.empty_valid _,by intro x hx; contradiction,BucketMemory.empty_valid hp point,
    fun i u seen => by rw [clear] at seen; contradiction,fun i j seen => (seen (clear _)).elim,
    ⟨fun B => Maintained.Partition.seed B _ (epoch_parameters hj).2.2.1,fun i u seen => by rw [clear] at seen; contradiction⟩,
    fun _ => Nat.lt_irrefl 0,fun i u hu => by contradiction,fun _ h => h.elim (by simp),by simp⟩

def insertKey (hp : VerticalHeap H D) (g : ℕ) (point : ℕ → Point) (s : Mutable H) (x : ℝ) : TimeM ℕ (Mutable H) :=
  let tree := Addressed.putExtent g x s.endpoints s.extents
  let db := BucketMemory.splits hp point s.bounds s.db tree.ret.1.2
  ⟨⟨⟨tree.ret.1.1,db.ret,s.bounds⟩,tree.ret.2⟩,tree.time+db.time+1⟩

theorem insertKey_ok {j hp point bs activity} (hj : 256≤j) (s : Mutable H) (state : s.Valid)
    (sem : Rep (D := D) j hp point bs activity s.toState) (x : ℝ) (inside : x ∈ Icc (-1) 1) :
    let z := insertKey hp (degree j) point s x
    z.ret.Valid ∧ Rep j hp point bs activity z.ret.toState ∧
      z.time ≤ (extend (degree j) hp point s.toState x).time+13*(s.endpoints.root.forget.height+1)+4 := by
  have props := Addressed.putExtent_ok (epoch_parameters hj).1 x s.endpoints sem.tree s.extents state
  have canon := sem.extend hj x inside
  refine ⟨props.2.1,?_,?_⟩
  · simpa [insertKey,extend,props.1] using canon
  · change (Addressed.putExtent _ _ _ _).time+(BucketMemory.splits hp point s.bounds s.db _).time+1 ≤ _
    rw [props.1]; change _ ≤ (Addressed.add _ _ _).time+(BucketMemory.splits hp point s.bounds s.db _).time+1+_+_
    have := props.2.2; omega

def location (s : Mutable H) (lo hi : ℝ) : TimeM ℕ (Option ℕ) :=
  match s.endpoints.root with
  | .empty => ⟨none,1⟩
  | .live h t =>
    let out := Addressed.locate lo hi h t
    ⟨some out.ret.addr,out.time+1⟩

theorem location_ok {g} (s : Mutable H) (wf : s.endpoints.Valid g) (fields : s.Valid) (lo hi : ℝ)
    (order : lo≤hi) (l : lo ∈ s.endpoints.root.forget.keys) (r : hi ∈ s.endpoints.root.forget.keys) :
    ∃ u, (location s lo hi).ret=some u ∧ s.endpoints.root.Owns lo hi u ∧ Icc lo hi ⊆ (s.extents u).span ∧
      (location s lo hi).time ≤ (s.endpoints.root.forget.height+1)*(2*Nat.clog 2 (2*g)+2)+1 := by
  generalize eq : s.endpoints.root=rt at l r ⊢
  cases rt with
  | empty => contradiction
  | live h t =>
    have ok := wf.1; rw [eq] at ok
    let z := (Addressed.locate lo hi h t).ret
    have old : s.extents z.addr=z := fields z (by rw [eq]; exact Addressed.locate_present ..)
    obtain ⟨_,fit,work⟩ := Addressed.locate_ok t ok lo hi order l r
    have owned := Addressed.locate_owner order t ok ⟨l,r⟩
    exact ⟨z.addr,by simp [location,eq,z],owned,by rw [old]; exact fit,by simpa [location,eq,Addressed.Root.forget,Cached.Root.height] using Nat.add_le_add_right work 1⟩

end DCH.IntervalTree.Maintenance
