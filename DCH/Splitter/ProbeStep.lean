module

public import DCH.Splitter.ProbeLayout
import Mathlib.Tactic

/-! One linked transition makes exactly the adjacent comparisons of the protected splitter. The two possible turns follow the bisection links, and the middle branch follows the next expansion link. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


def matchesStep (row : ℕ → α) (test : α → Bool × Bool) (s : State c) :
    OracleArray.State.Step s → Prop
  | .found i .. => walk test (atState row s)=(.found (row i),1)
  | .pause .. => walk test (atState row s)=(.pause (atState row s),1)
  | .next t .. => walk test (atState row s)=advance (walk test (atState row t))

theorem step_eq {row : ℕ → α} {test : α → Bool × Bool} {f : Oracle c}
    (colors : ∀i,test (row i)=f.read i) (s : State c) :
    matchesStep row test s (OracleArray.State.step f s) := by
  cases s with
  | grow lo hi stride k valid pow left right =>
    let j := min hi (lo+stride-1)
    have edge := valid.ordered
    have pos : stride≠0 := by omega
    have first := f.test valid (show lo≤j by unfold j;omega) (min_le_left ..)
    have link :
        atState row (.grow lo hi stride k valid pow left right) =
        let t := min hi (max (j+1) (hi+1-stride))
        Node.expand (neighbors row j) (neighbors row t) (layout row lo j 0)
          (layout row (j+1) t (2*stride)) (layout row (t+1) (hi+1) 0) := by
      rw [atState,layout,ite_eq_left (by omega),ite_eq_right pos]
      rfl
    unfold OracleArray.State.step
    simp only
    split
    · rename_i i h
      rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
      rfl
    · rename_i h
      rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
      rfl
    · rename_i h
      rw [h] at first
      have eq : j-1+1=j := by have := first.1; omega
      rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
      change advance (walk test (layout row lo j 0))=advance (walk test (layout row lo (j-1+1) 0))
      rw [eq]
    · rename_i h
      rw [h] at first
      let t := max (j+1) (hi+1-stride)
      have ordered := first.1
      have inside : t≤hi := by unfold t; omega
      have second := f.test first.2 (show j+1≤t from le_max_left ..) inside
      have eq : min hi t=t := min_eq_right inside
      dsimp only at link
      rw [eq] at link
      split
      · rename_i i seen
        rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
        rw [(probe_eq colors t).trans (congrArg (interpret row) seen)]
        rfl
      · rename_i seen
        rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
        rw [(probe_eq colors t).trans (congrArg (interpret row) seen)]
        rfl
      · rename_i seen
        rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
        rw [(probe_eq colors t).trans (congrArg (interpret row) seen)]
        rfl
      · rename_i seen
        rw [seen] at second
        have adj : t-1+1=t := by have := second.1;omega
        simp only [matchesStep]
        rw [link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
        rw [(probe_eq colors t).trans (congrArg (interpret row) seen)]
        change advance (walk test (layout row (j+1) t (2*stride)))=advance (walk test (layout row (j+1) (t-1+1) (2*stride)))
        rw [adj]
  | narrow lo hi k rem valid left width bound =>
    let j := lo+(hi-lo)/2
    have edge := valid.ordered
    have link :
        atState row (.narrow lo hi k rem valid left width bound) =
        Node.turn (neighbors row j) (layout row lo j 0) (layout row (j+1) (hi+1) 0) := by
      rw [atState,layout,ite_eq_left (by omega),ite_eq_left rfl]
      rfl
    have first := f.test valid (show lo≤j from Nat.le_add_right ..) (by unfold j;omega)
    unfold OracleArray.State.step
    simp only
    split
    · rename_i i h
      rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
      rfl
    · rename_i h
      rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
      rfl
    · rename_i h
      rw [h] at first
      have := first.1
      have eq : j-1+1=j := by omega
      cases rem with
      | zero => rw [pow_zero] at width;omega
      | succ =>
        rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
        change advance (walk test (layout row lo j 0))=advance (walk test (layout row lo (j-1+1) 0))
        rw [eq]
    · rename_i h
      rw [h] at first
      cases rem with
      | zero => rw [pow_zero] at width; have := first.1; omega
      | succ =>
        rw [matchesStep,link,walk,(probe_eq colors j).trans (congrArg (interpret row) h)]
        rfl

end DCH.OracleArray.ProbeTree
