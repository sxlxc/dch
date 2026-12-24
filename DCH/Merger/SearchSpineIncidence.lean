module

public import DCH.Merger.SearchSpineFacing
import Mathlib.Tactic

/-! Compute the lost-equality entries on one side. Each interval
uses its two incident nodes and the facing edge on the chosen input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
variable {α β : EdgeEquality T S K} {e f : EdgeEquality S T H} {g : Store}
  {i j : SiteEnd S T H}

open Physical.PaperReplace.EqualityIndex LostEquality
variable {face other : EndRow}

variable {fields : Ref → EndRow} {ptr : Ref} {right : Bool} {terminal : Point}
local notation "hits_" => LostEquality.Entry Links.Ref

def faceHit (g : Store) (fields : Ref → EndRow) (right : Bool) (ptr : Ref) : List hits_ :=
  match (localDestination g right ptr (fields ptr)).ret with
  | some pivot => [⟨pivot.point,right,ptr⟩]
  | none => []

def hits (g : Store) (fields : Ref → EndRow) (x : Slot) : List hits_ :=
  (if x.2.2.2.1.crossing then faceHit g fields true (ref x) else []) ++
  (if x.2.2.2.2.crossing then faceHit g fields false (g.next (ref x)) else [])

/-- Include four tag and link tests, the two endpoint-field reads,
each local incidence test and constant-length reply construction. -/
def readHits (g : Store) (fields : Ref → EndRow) : Tape → TimeM ℕ (List hits_)
  | [] => do TimeM.tick 1; pure []
  | x::xs => do
    TimeM.tick 72
    let rest ← readHits g fields xs
    pure (hits g fields x ++ rest)

theorem hit_cost (g : Store) (fields : Ref → EndRow) (x : Slot) :
    (localDestination g true (ref x) (fields (ref x))).time+
      (localDestination g false (g.next (ref x)) (fields (g.next (ref x)))).time+
      8*(hits g fields x).length+14≤72 := by
  rw [local_cost,local_cost]
  have one (dir ptr) : (faceHit g fields dir ptr).length≤1 := by
    unfold faceHit
    split <;> simp
  have bound (bit : Bool) (dir : Bool) (ptr : Ref) :
      (if bit then faceHit g fields dir ptr else []).length≤1 := by
    cases bit
    · exact Nat.zero_le _
    · exact one _ _
  rw [hits,List.length_append]
  have first := bound x.2.2.2.1.crossing true (ref x)
  have last := bound x.2.2.2.2.crossing false (g.next (ref x))
  omega

theorem read_hits (g : Store) (fields : Ref → EndRow) (xs : Tape) :
    (readHits g fields xs).ret=xs.flatMap (hits g fields) ∧
    (readHits g fields xs).time=72*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [readHits,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,TimeM.time_pure,
      ih.1,ih.2,List.flatMap_cons,List.length_cons]
    exact ⟨trivial,by omega⟩

end Spine
end DCH.Merger.ReversePatch
