module

public import DCH.Merger.ReversePatchRecords
import Mathlib.Tactic

/-! Strict widths and ordered blocks make a guard identify a unique anchor. The membership and order arguments are proofs, with no runtime search. -/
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



structure Layout (was : List Prior) : Prop where
  sorted : OrderedBlocks was
  wide : ∀m∈was, m.a.point.1<m.b.point.1

theorem layout (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :
    Layout other.blocks := by
  refine ⟨(blocks_layout path other).1,?_⟩
  induction path with
  | done => cases other; simp [Opposite.blocks]
  | step cell tail ih =>
    cases cell with
    | forward => cases other with | forward _ _ more => exact ih more
    | reverse e f width neg =>
      cases other with
      | reverse _ _ a b low high cells more =>
        intro z mz
        rcases List.mem_cons.mp mz with rfl|next
        · exact (congrArg Prod.fst low).trans_lt (width.trans_eq (congrArg Prod.fst high).symm)
        · exact ih more z next

theorem apart (sorted : OrderedBlocks was) (ml : m∈was) (mr : k∈was) (ne : m≠k) :
    m.b.point.1≤k.a.point.1 ∨ k.b.point.1≤m.a.point.1 := by
  induction was with
  | nil => cases ml
  | cons z tail ih =>
    obtain ⟨first,last⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp ml with rfl|later
    · exact .inl (first k ((List.mem_cons.mp mr).resolve_left ne.symm))
    rcases List.mem_cons.mp mr with rfl|after
    · exact .inr (first m later)
    · exact ih last later after

theorem Layout.unique (ok : Layout was) (ml : m∈was) (mr : k∈was)
    (same : m.a.point=k.a.point ∨ m.b.point=k.b.point) : m=k := by
  by_contra ne
  have a := ok.wide m ml
  have b := ok.wide k mr
  rcases same with same|same <;> rcases apart ok.sorted ml mr ne with sep|sep <;>
    have eq := congrArg Prod.fst same <;> linarith

variable {mid : List (HeldSegment S K source)}

theorem first (ok : Layout was) (part : mid ⊆ was) (ml : m∈was) (key : m.b.point=low)
    (fst : ∃k,mid.head?=some k ∧ k.b.point=low) : ∃t,mid=m::t := by
  obtain ⟨k,kf,name⟩ := fst
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp kf
  have eq := ok.unique ml (part List.mem_cons_self) (.inr (key.trans name.symm))
  exact ⟨t,by rw [eq]⟩

theorem last (ok : Layout was) (part : mid ⊆ was) (mr : k∈was) (key : k.a.point=high)
    (lst : ∃m,mid.getLast?=some m ∧ m.a.point=high) : ∃t,mid=t++[k] := by
  obtain ⟨m,kl,name⟩ := lst
  obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp kl
  have eq := ok.unique mr (part (List.mem_append_right _ List.mem_cons_self)) (.inl (key.trans name.symm))
  exact ⟨t,by rw [eq]⟩

theorem both (ok : Layout was) (part : mid ⊆ was) (width : low.1≤high.1)
    (ml : m∈was) (mr : k∈was) (kl : m.b.point=low) (kr : k.a.point=high)
    (fst : ∃i,mid.head?=some i ∧ i.b.point=low) (lst : ∃i,mid.getLast?=some i ∧ i.a.point=high) :
    ∃t,mid=m::(t++[k]) := by
  obtain ⟨s,h⟩ := first ok part ml kl fst
  obtain ⟨t,z⟩ := last ok part mr kr lst
  cases t with
  | nil =>
    have eq : m=k := (List.cons.inj (h.symm.trans z)).1
    subst k
    rw [←kl,←kr] at width
    exact False.elim ((ok.wide m ml).not_ge width)
  | cons i tail =>
    have eq : m=i := (List.cons.inj (h.symm.trans z)).1
    subst i
    exact ⟨tail,z⟩

end ReversePatch
end DCH.Merger
