module

public import DCH.Merger.FirstBypass
import Mathlib.Tactic

/-! # Movement multiplicity of a family of executed bridge searches

The family is indexed by distinct final union edges. Search results come
from the directional walk with its local jump table. Both multiplicity
hypotheses about the histories follow from the executable walk.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

/-- A represented search starting on the equality side of both contacts.
All reported movements are computed from its chain records and tables. -/
structure ExecutedSearch where
  U : Finset Point
  V : Finset Point
  A : SearchChain U
  B : SearchChain V
  z : ℝ
  left : ∀ p ∈ U, p.1 < z
  right : ∀ p ∈ V, z < p.1
  jumps : Bypasses
  gi : ℕ
  gj : ℕ
  slope : ℝ
  goal : BridgeContacts U V (A.node gi).point (B.node gj).point slope
  start : SearchPosition
  valid : start.Valid A.length B.length gi gj
  facing : start.Facing gi gj

namespace ExecutedSearch
variable (s : ExecutedSearch)

def finish := ((s.A.node s.gi).point,(s.B.node s.gj).point)

def jumpPair (j : JumpKey) :=
  (inputAt s.A s.B (j.1,j.2.1),inputAt s.A s.B (j.1,j.2.2))

def first := (firstJump s.A s.B s.z s.jumps (s.start.size+1) s.start).map s.jumpPair

theorem complete : ∃ r, bridgeLoop s.A s.B s.z s.jumps (s.start.size+1) s.start = some r ∧
    r.Valid s.A s.B s.start := bridgeLoop_correct s.A s.B s.left s.right s.jumps s.goal
  (s.start.size+1) s.start s.valid (Nat.lt_succ_self _)

def result : SearchResult := s.complete.choose

theorem result_spec :
    bridgeLoop s.A s.B s.z s.jumps (s.start.size+1) s.start = some s.result ∧
      s.result.Valid s.A s.B s.start := s.complete.choose_spec

def departed := s.result.departures.map (inputAt s.A s.B)

private theorem eqIndex {S : Finset Point} (chain : SearchChain S) {i j : ℕ}
    (hi : i < chain.length) (hj : j < chain.length) (eq : (chain.node i).point = (chain.node j).point) :
    i = j := by
  have same := congrArg Prod.fst eq
  exact le_antisymm (le_of_not_gt (fun lt => same.not_gt ((chain.ordered j hj i hi).mp lt)))
    (le_of_not_gt (fun lt => same.not_lt ((chain.ordered i hi j hj).mp lt)))

theorem departed_nodup : s.departed.Nodup := by
  apply s.result_spec.2.once.map_on
  rintro ⟨a,i⟩ hi ⟨b,j⟩ hj eq
  have hin := s.result_spec.2.initial _ hi
  have hjn := s.result_spec.2.initial _ hj
  have lv := s.valid.2.2.1
  have rv := s.valid.2.2.2.2.2
  have sep (k) (hk : k < s.A.length) (n) (hn : n < s.B.length) :=
    (s.left _ (upperVertices_subset _ (s.A.valid _ hk).vertex)).trans
      (s.right _ (upperVertices_subset _ (s.B.valid _ hn).vertex))
  cases a <;> cases b <;> simp only [SearchPosition.Inside,Bool.false_eq_true,↓reduceIte,inputAt] at *
  · exact congrArg (Prod.mk false) (eqIndex s.A (hin.2.trans_le lv) (hjn.2.trans_le lv) eq)
  · exact ((sep _ (hin.2.trans_le lv) _ (hjn.2.trans_le rv)).ne (congrArg Prod.fst eq)).elim
  · exact ((sep _ (hjn.2.trans_le lv) _ (hin.2.trans_le rv)).ne (congrArg Prod.fst eq.symm)).elim
  · exact congrArg (Prod.mk true) (eqIndex s.B (hin.2.trans_le rv) (hjn.2.trans_le rv) eq)

def UsesTable (P : Finset (Point × Point)) : Prop :=
  ∀ axis i dir j, s.jumps axis i dir = some j → s.jumpPair (axis,i,j) ∈ P

theorem history {P : Finset (Point × Point)} (table : s.UsesTable P) :
    (∀ p, s.first = some p → p ∈ P ∧ p.1.1 ∈ Ioo s.finish.1.1 s.finish.2.1) ∧
    (s.first = none → ∀ p ∈ s.departed, p.1 ∈ Icc s.finish.1.1 s.finish.2.1) := by
  have spec := firstJump_spec s.A s.B s.left s.right s.jumps s.goal s.valid s.facing s.result_spec.1
  cases first : firstJump s.A s.B s.z s.jumps (s.start.size+1) s.start with
  | none =>
    rw [first] at spec
    refine ⟨by simp [ExecutedSearch.first,first],fun _ p hp => ?_⟩
    obtain ⟨k,hm,rfl⟩ := List.mem_map.mp hp
    exact ⟨(spec k hm).1.le,(spec k hm).2.le⟩
  | some j =>
    obtain ⟨axis,i,j⟩ := j
    rw [first] at spec
    obtain ⟨span,dir,entry⟩ := spec
    refine ⟨?_,by simp [ExecutedSearch.first,first]⟩
    intro p hp
    obtain rfl : s.jumpPair (axis,i,j) = p := by simpa [ExecutedSearch.first,first] using hp
    exact ⟨table _ _ _ _ entry,span⟩

end ExecutedSearch

/-- Construct the multiplicity witness directly from the run for each
distinct repaired union edge. Table entries are directed point pairs in
the common bounded set saved for this replacement. -/
def executedRuns (E : Finset (Point × Point)) (run : Point × Point → ExecutedSearch) : BridgeRuns :=
  ⟨E,fun e => (run e).first,fun e => (run e).departed⟩

theorem executedRuns_valid {S : Finset Point} {E P : Finset (Point × Point)}
    (run : Point × Point → ExecutedSearch)
    (edges : ∀ e ∈ E, Adjacent (upperVertices S) e.1 e.2)
    (found : ∀ e ∈ E, (run e).finish = e) (table : ∀ e ∈ E, (run e).UsesTable P) :
    (executedRuns E run).Valid (upperVertices S) P := by
  refine ⟨upperVertex_x_injective,edges,fun e _ => (run e).departed_nodup,?_,?_⟩
  · intro e he b first
    have h := ((run e).history (table e he)).1 b first
    rwa [found e he] at h
  · intro e he first p moved
    have h := ((run e).history (table e he)).2 first p moved
    rwa [found e he] at h

end DCH.Merger
