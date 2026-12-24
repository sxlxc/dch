module

public import DCH.Merger.SearchSpineRays
public import DCH.Merger.SearchSpineTrim
import Mathlib.Tactic

/-! At a skipped query in the shadow of a retained ray,
the canonical pin designates the same station on both tapes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links
variable {d e l r : Point} {α β : Signal} {k : Cut}
  {g : Store} {dir rev : Bool} {at_ : ℝ} {ptr : Ref}

theorem Near.start (h : Near xs true a b) (line : Line l r xs)
    (one : x∈xs) (two : y∈xs) (meet : x.2.1=y.1) (last : y.2.1=b) : x.1=a := by
  cases h with
  | @shield u v i j eq =>
    cases line.same_end two j last
    cases line.same_end one i (meet.trans eq.symm)
    rfl

theorem Near.stop (h : Near xs true a b) (line : Line l r xs)
    (one : x∈xs) (two : y∈xs) (meet : x.2.1=y.1) (first : x.1=a) : y.2.1=b := by
  cases h with
  | @shield u v i j eq =>
    cases line.same_start one i first
    cases line.same_start two j (meet.symm.trans eq)
    rfl

theorem first_pin (line : Line l r xs) (track : Track α β xs)
    (wide : l.1<r.1) (tidy : ∀x∈xs,Tidy x)
    (lo : l.1≤at_) (hi : at_<α.right) :
    Position b xs at_ (atGuard b l) := by
  obtain ⟨x,m,first,eq⟩ := leftmost line track wide
  rw [←eq] at hi
  have lt := hi.trans_le (tidy x m).hi
  exact ⟨x,m,⟨(congrArg Prod.fst first).trans_le lo,lt.le⟩,by rw [key_left hi.le lt,first]⟩

theorem last_pin (line : Line l r xs) (track : Track α β xs)
    (wide : l.1<r.1) (tidy : ∀x∈xs,Tidy x)
    (lo : β.left<at_) (hi : at_≤r.1) :
    Position b xs at_ (atGuard b r) := by
  obtain ⟨x,m,last,eq⟩ := rightmost line track wide
  rw [←eq] at lo
  have lt := (tidy x m).lo.trans_lt lo
  have le := hi.trans_eq (congrArg Prod.fst last.symm)
  exact ⟨x,m,⟨lt.le,le⟩,by rw [(tidy x m).key_right lo.le lt le,last]⟩

theorem old_sub (k : Cut) : k.old⊆k.before :=
  fun _ m => List.mem_append_right _ (List.mem_append_left _ m)

theorem Stretch.unmoved (s : Stretch k a b l r α β)
    (tidy : ∀x∈k.before,Tidy x) (pos : at_∈Icc l.1 r.1)
    (shadow : at_<α.right ∨ β.left<at_)
    (old : Position b k.before at_ ptr) : Position b k.after at_ ptr := by
  have one : ∀x∈k.old,Tidy x := fun _ m => tidy _ (old_sub k m)
  have two : ∀x∈k.fresh,Tidy x := fun _ m => s.tidy _ (fresh_sub k m)
  rcases shadow with low|high
  · have eq := Position.unique s.before old
      ((first_pin s.old s.first s.wide one pos.1 low).mono (old_sub k))
    rw [eq]
    exact (first_pin s.fresh s.second s.wide two pos.1 low).mono (fresh_sub k)
  · have eq := Position.unique s.before old
      ((last_pin s.old s.first s.wide one high pos.2).mono (old_sub k))
    rw [eq]
    exact (last_pin s.fresh s.second s.wide two high pos.2).mono (fresh_sub k)

end Spine
end DCH.Merger.ReversePatch
