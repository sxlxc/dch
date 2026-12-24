module

public import DCH.Merger.SearchSpineEdges
import Mathlib.Tactic

/-! Match the exterior of the reverse publication with the parts of the old list outside the working guards. The positional equalities come from the first pass. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseJobs ReverseWing

variable {S T V : Finset Point} {H K : Finset Shortcut} {source : CandidateTable V}
  {tab : CandidateTable T} {v : SpliceView} {low high : Point} {read : GuardAccess}
  {was mid : List (HeldSegment S K source)} {m k : HeldSegment S K source}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {time : ℕ} {tip₁ tip₂ : Option Point}
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {first middle last : List (HeldSegment S K source)} {left right : Bool}

def Border (low high : Point) (left right : Bool) (first last : List Prior)
    (out fresh : Tape) : Prop :=
  ∃before front back after pre post, first=before++front ∧ last=back++after ∧
    LeftEdge low left front pre ∧ RightEdge high right back post ∧
    out=(flat before++pre)++(fresh++(post++flat after))

theorem border (ok : Layout was) (width : low.1≤high.1)
    (old : was=first++(middle++last))
    (run : Output v read low high was tip₁ tip₂ core out time xs)
    (frame : Ranked v low high was out rest first.length last.length) :
    Border low high (inward v false low) (inward v true high) first last (flat rest) xs ∧
      xs.length≤(flat core).length+time := by
  obtain ⟨a,b,⟨mid,det,head,tail⟩,⟨u,w,new,leftEq,rightEq⟩,pre,post⟩ := frame
  have part : mid ⊆ was := by
    rw [det]
    exact fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
  obtain ⟨f,i,g,s,t,h,l,r,image,cost⟩ := edges ok part width head tail run
  have agree : first++(middle++last)=(a++f)++(i++(g++b)) := by
    rw [←old,det,h]
    simp only [List.append_assoc]
  obtain ⟨one,more⟩ := List.append_inj agree (by rw [List.length_append,l.length,pre])
  have two := List.append_inj_right' more (by rw [List.length_append,r.length,post])
  refine ⟨⟨a,f,g,b,s,t,one,two,l,r,?_⟩,cost⟩
  rw [new,flat_append,flat_append,keep leftEq,keep rightEq,image]
  simp only [List.append_assoc]

end Spine
end DCH.Merger.ReversePatch
