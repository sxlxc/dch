module

public import DCH.Merger.SearchSpineLedger
import Mathlib.Tactic

/-! Store the input side on each interval. Turning the view
exchanges which value is queried without rewriting any bits. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links
abbrev SideBits := Ref → Bool
variable {bits : SideBits} {d : Bool}

def LabelledBy (bits : SideBits) (d : Bool) (xs : Tape) :=
  ∀x∈xs,bits (ref x)=d

def Divides (bits : SideBits) (d : Bool) (xs ys : Tape) :=
  LabelledBy bits d xs ∧ LabelledBy bits (!d) ys

theorem Divides.flip (ok : Divides bits d xs ys) : Divides bits (!d) ys xs :=
  ⟨ok.2,by rw [Bool.not_not]; exact ok.1⟩

def RemovedFrom (bits : SideBits) (d : Bool) (xs : Tape) :=
  xs.filter (fun x => bits (ref x)==d)

theorem RemovedFrom.length : (RemovedFrom bits d xs).length≤xs.length :=
  List.length_filter_le ..

theorem Divides.removed (ok : Divides bits d xs ys) (total : zs.Perm (xs++ys)) :
    (RemovedFrom bits d zs).Perm xs := by
  unfold RemovedFrom
  apply (total.filter _).trans
  rw [List.filter_append,List.filter_eq_self.mpr (fun x h => beq_iff_eq.mpr (ok.1 x h)),
    List.filter_eq_nil_iff.mpr (fun x h => by simp [ok.2 x h]),List.append_nil]

theorem disjoint_refs (nd : (refs (xs++ys)).Nodup) (mx : x∈xs) (my : y∈ys) : ref x≠ref y := by
  rw [refs,List.map_append] at nd
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem mx) _ (List.mem_map_of_mem my)

def tag (d : Bool) (bits : SideBits) : Tape → TimeM ℕ SideBits
  | [] => do TimeM.tick 1; pure bits
  | x::tail => do
    TimeM.tick 5
    let rest ← tag d bits tail
    pure (Function.update rest (ref x) d)

theorem tag_writes (bits : SideBits) (d : Bool) (xs : Tape) :
    (tag d bits xs).time=5*xs.length+1 ∧
    ∀i,(tag d bits xs).ret i=if i∈refs xs then d else bits i := by
  induction xs with
  | nil => simp [tag,refs]
  | cons x tail ih =>
    simp only [tag,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure,
      List.length_cons,ih.1]
    refine ⟨by omega,fun i => ?_⟩
    by_cases eq : i=ref x
    · simp [refs,eq]
    · rw [Function.update_of_ne eq,ih.2]
      simp [refs,eq]

def stamp (d : Bool) (bits : SideBits) (xs ys : Tape) : TimeM ℕ SideBits := do
  let b ← tag (!d) bits ys
  tag d b xs

theorem stamped (bits : SideBits) (d : Bool) (xs ys : Tape) (nd : (refs (xs++ys)).Nodup) :
    let result := stamp d bits xs ys
    result.time=5*(xs.length+ys.length)+2 ∧ Divides result.ret d xs ys ∧
    ∀j,j∉refs (xs++ys) → result.ret j=bits j := by
  simp only [stamp,TimeM.time_bind,TimeM.ret_bind,(tag_writes ..).1]
  refine ⟨by omega,⟨?_,?_⟩,?_⟩
  · intro x m
    rw [(tag_writes ..).2,ite_eq_left (show ref x∈refs xs from List.mem_map_of_mem m)]
  · intro y m
    have no : ref y∉refs xs := by
      intro hit
      obtain ⟨x,mx,eq⟩ := List.mem_map.mp hit
      exact disjoint_refs nd mx m eq
    rw [(tag_writes ..).2,ite_eq_right no,(tag_writes ..).2,
      ite_eq_left (show ref y∈refs ys from List.mem_map_of_mem m)]
  intro i no
  have pair : i∉refs xs ∧ i∉refs ys := by simpa [refs] using no
  rw [(tag_writes ..).2,ite_eq_right pair.1,(tag_writes ..).2,ite_eq_right pair.2]

end Spine
end DCH.Merger.ReversePatch
