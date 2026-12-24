module

public import DCH.Merger.ReversePatchDouble
public import DCH.Merger.ReversePatchLayout
import Mathlib.Tactic

/-! Compute the linked interval rewritten by each of the five boundary actions of the second pass. Both exterior lists remain in place. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReversePatch
open ReverseJobs ReverseWing

variable {V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V} {tab : CandidateTable T}
  {p q r : SiteEnd T S K} {s : HeldSites tab p q} {n t time : ℕ} {x : ℝ}
  {v : SpliceView} {d : Bool}
local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "U" => PointCertificate T S K
local notation "Inv" => StoredBand T S K
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {table : CandidateTable S} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {block : HeldSegment S K tab}
  {blocks : List (HeldSegment S K tab)} {js : List Job}

variable {read : GuardAccess} {low high hit : Point} {was : List (HeldSegment S K source)}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {l r' : Point} {f g : EdgeEquality S T H} {m k : HeldSegment S K source}
  {i j : PointCertificate V S K} {h z : PointCertificate T S K}
  {left right : EdgeEquality V S K} {e e' : EdgeEquality T S K}



variable {mid : List (HeldSegment S K source)}

theorem rewrite_middle (ok : Layout was) (part : mid ⊆ was) (width : low.1≤high.1)
    (head : inward v false low=true → ∃m,mid.head?=some m ∧ m.b.point=low)
    (tail : inward v true high=true → ∃m,mid.getLast?=some m ∧ m.a.point=high)
    (run : MarginRun v read low high was stream core out time) :
    Change (flat mid) (flat out) ((flat core).length+time) := by
  cases run with
  | closed core _ _ =>
    exact ⟨⟨[],flat mid,flat core,[]⟩,by simp [Cut.before],by simp [Cut.after],by simp⟩
  | left core onL _ ml key _ action =>
    obtain ⟨rem,rfl⟩ := first ok part ml key (head onL)
    obtain ⟨pre,new,u,z,was,sideEq,cost⟩ := left_records action
    refine ⟨⟨pre,[u,z]++flat rem,new++flat core,[]⟩,?_,?_,?_⟩
    · simp only [flat_cons,Cut.before,was,List.append_nil,List.append_assoc]
    · simp only [flat_append,Cut.after,sideEq,List.append_nil,List.append_assoc]
    · rw [List.length_append]
      omega
  | right core _ onR mr key _ action =>
    obtain ⟨rem,rfl⟩ := last ok part mr key (tail onR)
    obtain ⟨post,new,u,z,was,sideEq,cost⟩ := right_records action
    refine ⟨⟨[],flat rem++[u,z],flat core++new,post⟩,?_,?_,?_⟩
    · rw [flat_append,flat_single]
      simp only [Cut.before,was,List.nil_append,List.append_assoc]
    · simp only [flat_append,Cut.after,sideEq,List.nil_append,List.append_assoc]
    · rw [List.length_append]
      omega
  | both core onL onR ml mr kl kr _ _ front back =>
    obtain ⟨rem,rfl⟩ := both ok part width ml mr kl kr (head onL) (tail onR)
    exact (separate_records front back rem core).widen (by omega)
  | joined onL onR ml mr kl kr _ action =>
    obtain ⟨rem,rfl⟩ := both ok part width ml mr kl kr (head onL) (tail onR)
    exact (joined_records action rem).widen (by omega)

theorem margins (ok : Layout was) (width : low.1≤high.1)
    (run : MarginRun v read low high was stream core out time)
    (restored : Restored v low high was out rest) :
    Change (flat was) (flat rest) ((flat core).length+time) := by
  obtain ⟨left,right,⟨mid,old,head,tail⟩,pre,post,new,firstEq,lastEq⟩ := restored
  have part : mid ⊆ was := by
    rw [old]
    exact fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
  have result := rewrite_middle ok part width head tail run
  rw [old,new,flat_append,flat_append,flat_append,flat_append,keep firstEq,keep lastEq]
  exact result.around _ _

end ReversePatch
end DCH.Merger
