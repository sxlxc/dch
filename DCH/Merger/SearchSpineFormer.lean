module

public import DCH.Merger.SearchSpineClosure
import Mathlib.Tactic

/-! A query missed by all reverse jobs was already active before
the edit. At either unchanged neighbor its two roof heights are exactly
equal, so the argument also covers the boundary of the open edit. -/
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

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

open ReverseWing ReverseJobs CreateShortcuts Links
variable {l r' : Point} {m : HeldSegment S K source} {at_ : ℝ}
  {js : List Job} {stream : List (SiteBand S T H)}

local notation "active" => reverseZone S T H
local notation "slab" => Icc (Prod.fst (SiteEnd.point i₀)) (Prod.fst (SiteEnd.point j₀))
local notation "model_" => RoofSite S T (discretize T H) H (Prod.fst (SiteEnd.point a₀)) (Prod.fst (SiteEnd.point b₀))
local notation "local_" => RoofSite S T (discretize T H) H (Prod.fst (SiteEnd.point i₀)) (Prod.fst (SiteEnd.point j₀))


variable {d : Point} {N : Finset Shortcut} {range : Set ℝ}

theorem avoid_edit (yes : Supplied phase v prior tab js)
    (fr : FringeInput part prior v l r' T) (model : model_)
    (lim : at_∈closure active) (off : Avoids js at_) :
    at_≤l.1 ∨ r'.1≤at_ := by
  refine avoid_closed (range:=Iic l.1 ∪ Ici r'.1) ?_
    (isClosed_Iic.union isClosed_Ici) lim off
  intro z neg free
  rcases yes.outside fr model neg free with ⟨e,h,lt⟩|⟨e,h,gt⟩
  · cases Option.some.inj (h.symm.trans fr.left)
    exact .inl lt.le
  · cases Option.some.inj (h.symm.trans fr.right)
    exact .inr gt.le

theorem roof_at_end (edit : v.Valid V T) (where_ : d∈v.leftEnd ∨ d∈v.rightEnd)
    (eq : at_=d.1) : roof (UpperChain V) at_=roof (UpperChain T) at_ := by
  obtain ⟨old,new⟩ := edit.anchor_present where_
  rw [eq,←RoofSite.vertex_height old,←RoofSite.vertex_height new]

theorem roof_before (fr : FringeInput part prior v l r' T)
    (pos : at_∈Icc a₀.point.1 b₀.point.1)
    (out : at_≤l.1 ∨ r'.1≤at_) : roof (UpperChain V) at_≤roof (UpperChain T) at_ := by
  have same (o : v.Outside at_) : roof (UpperChain V) at_≤roof (UpperChain T) at_ := by
    have vertex : (at_,roof (UpperChain V) at_)∈upperClosure V := by
      have mem : (at_,roof (UpperChain (discretize V H)) at_)∈upperClosure (discretize V H) :=
        closure_iff_roof.mpr ⟨span_between (endpoint_mem a₀) (endpoint_mem b₀) pos,le_rfl⟩
      rw [discretize_exact] at mem
      exact closure_iff_roof.mpr ⟨(closure_iff_roof.mp (mem_clippedRegion.mp mem).1).1,le_rfl⟩
    exact (closure_iff_roof.mp
      ((fr.edit.outside_closure (p:=(at_,roof (UpperChain V) at_)) o).mp vertex)).2
  rcases out with lo|hi
  · rcases lo.eq_or_lt with eq|lt
    · exact (roof_at_end fr.edit (.inl fr.left) eq).le
    · exact same (.inl ⟨l,fr.left,lt⟩)
  · rcases hi.eq_or_lt with eq|lt
    · exact (roof_at_end fr.edit (.inr fr.right) eq.symm).le
    · exact same (.inr ⟨r',fr.right,lt⟩)

theorem former (yes : Supplied phase v prior tab js)
    (fr : FringeInput part prior v l r' T) (model : model_)
    (rev : Opposite (K:=K) tab ss.bands)
    (lo : u.point=a₀.point) (hi : w.point=b₀.point)
    (domain : ∀x∈Icc u.point.1 w.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (pos : d.1∈Icc a₀.point.1 b₀.point.1) (m : d∈ClippedChain S N)
    (zone : d.1∈forwardZone T S N) (was : d∈ClippedChain S K)
    (off : Avoids js d.1) :
    d.1∈forwardZone V S K ∧
      (d.1∈closure active ∨ d.1=a₀.point.1 ∨ d.1=b₀.point.1) := by
  have supported_ : d.1∈closure active ∨ d.1=a₀.point.1 ∨ d.1=b₀.point.1 := by
    rcases pos.1.eq_or_lt with eq|lt
    · exact .inr (.inl eq.symm)
    rcases pos.2.eq_or_lt with eq|gt
    · exact .inr (.inr eq)
    have cuts (k) (h : k∈H) := (fr.cuts _ h).shrink (Set.Subset.rfl : upperClosure S⊆_) fr.shrink
    exact .inl (query_closure ss rev fr.gp fr.dis cuts domain (by rw [lo,hi];exact ⟨lt,gt⟩) m zone)
  have out : d.1≤l.1 ∨ r'.1≤d.1 := by
    rcases supported_ with lim|eq|eq
    · exact avoid_edit yes fr model lim off
    · exact .inl (eq.trans_le fr.low.1)
    · exact .inr (fr.high.2.trans_eq eq.symm)
  exact ⟨((roof_before fr pos out).trans zone).trans_eq
    ((clipped_top m).symm.trans (clipped_top was)),supported_⟩

end Spine
end DCH.Merger.ReversePatch
