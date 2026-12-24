module

public import DCH.JoinDelete.ExtractorCost
import Mathlib.Tactic

/-! The shape constructed by MakeSet and Join. A branch marked for
extraction holds the odd-level merger on the left and its buffer on the
right. While flushing the current root only its size inequality may be
pending. All proper descendants retain both extractor invariants. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

inductive Form
  | leaf
  | branch (check : Bool) (left right : Form)

def Form.join (a b : Form) := branch true (.branch false a b) .leaf

def Form.proper : Form → Bool
  | .leaf => false
  | .branch .. => true

def Form.RootOK (check strong : Bool) {σ} (c x : Node σ) : Prop :=
  check = true → c.proper = true ∧ x.proper = false ∧ x.store ⊆ vertexFinset (c.store ∪ x.store) ∧
    (strong = true → 2*(vertexFinset (c.store ∪ x.store)).card ≤ (vertexFinset c.store).card + 3*x.store.card)

def Form.Fits {σ} : Form → Bool → Node σ → Prop
  | .leaf, _, .leaf _ => True
  | .branch check l r, strong, .fork a b _ _ =>
    l.Fits true a ∧ r.Fits true b ∧ RootOK check strong a b
  | _, _, _ => False

theorem Form.Fits.weaken {σ} {f : Form} {s : Node σ} (h : f.Fits true s) : f.Fits false s := by
  cases f <;> cases s <;> try exact h
  exact ⟨h.1,h.2.1,fun c => ⟨(h.2.2 c).1,(h.2.2 c).2.1,(h.2.2 c).2.2.1,by simp⟩⟩

theorem Form.Fits.proper {σ} {f : Form} {s : Node σ} {b : Bool} (h : f.Fits b s) :
    s.proper = f.proper := by
  cases f <;> cases s <;> first | rfl | contradiction

/-- Shrinking either child preserves the geometric extractor invariant.
During a cascade the size check may be deferred to its final return. -/
theorem Form.after_children {σ} {check strong : Bool} {l r : Form} {a b a' b' : Node σ}
    {m n loc addr} (old : (Form.branch check l r).Fits strong (.fork a b m loc))
    (al : l.Fits true a') (br : r.Fits true b') (subA : a'.store ⊆ a.store) (subB : b'.store ⊆ b.store) :
    (Form.branch check l r).Fits false (.fork a' b' n addr) := by
  refine ⟨al,br,fun h => ?_⟩
  obtain ⟨pa,pb,outer,_⟩ := old.2.2 h
  refine ⟨al.proper.trans (old.1.proper.symm.trans pa),br.proper.trans (old.2.1.proper.symm.trans pb),?_,by simp⟩
  intro p hp
  exact visible_in_child (union_subset_union subA subB) (mem_union_right _ hp) (outer (subB hp))

def Form.side (d : Bool) (l r : Form) := if d then r else l

theorem Form.after_side {σ d check strong} {l r : Form} {c c' b : Node σ} {m loc n addr}
    (old : (Form.branch check l r).Fits strong (forkAt d c b m loc))
    (newC : (Form.side d l r).Fits true c') (sub : c'.store ⊆ c.store) :
    (Form.branch check l r).Fits false (forkAt d c' b n addr) := by
  cases d
  · exact Form.after_children old newC old.2.1 sub Subset.rfl
  · exact Form.after_children old old.1 newC Subset.rfl sub

theorem Form.child_fits {σ d check strong} {l r : Form} {c b : Node σ} {m loc}
    (old : (Form.branch check l r).Fits strong (forkAt d c b m loc)) :
    (Form.side d l r).Fits true c := by
  cases d
  · exact old.1
  · exact old.2.1

def TraversalState.fullEnergy {σ} (live : Point → Bool) (s : TraversalState σ) : ℤ :=
  s.mergerUnits + s.tree.totalCredit live

def removalUnits (f : Form) : ℤ := if f.proper then 17 else 5

theorem removalUnits_ge (f : Form) : 5 ≤ removalUnits f := by cases f <;> simp [removalUnits,Form.proper]

@[simp] theorem forkAt_totalCredit {σ} (live : Point → Bool) (d : Bool) (c b : Node σ) (m loc) :
    (forkAt d c b m loc).totalCredit live = c.totalCredit live + b.totalCredit live +
      4*levelCredit live (c.store ∪ b.store) := by
  cases d <;> simp [forkAt,Node.totalCredit,Node.internalCredit,Node.credit,union_comm,add_comm] <;> ring

/-- Flushing a raw merger report charges each recursive erasure against a
marked locator. The coefficient can be higher for a proper internal root. -/
theorem CleanRun.flush_units {σ} {step : PhysicalStep σ} {live a b ps acc out v d g} (k : ℤ)
    (each : ∀ s p t L, step s p t L → t.fullEnergy live + liveCount live L + k ≤
      s.fullEnergy live + k*deadCount live L)
    (run : CleanRun step live a ps acc b out v d g) :
    b.fullEnergy live + out.length - acc.length + k*deadCount live ps ≤
      a.fullEnergy live + liveCount live ps := by
  induction run with
  | nil => simp [deadCount,liveCount]
  | keep h _ ih => simp [liveCount,deadCount,h] at *; omega
  | drop h raw _ _ i j =>
    have delta := each _ _ _ _ raw
    simp [liveCount,deadCount,h,Int.mul_add] at *
    linarith

end DCH.JoinDelete
