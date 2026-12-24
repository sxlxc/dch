module

public import DCH.Merger.SearchSpineTables
public import DCH.Merger.Machine.StationBatch
public import DCH.Merger.Machine.StationPinJoin
import Mathlib.Tactic

/-! Correctness of both attachment streams around the same
published interval. No clipped vertex outside those streams is read
by the update. -/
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

variable {L R : Point} {α β : Signal} {k : Cut} {ptr : Ref}

variable {g : Store} {ps qs : List Point} {G : Finset Shortcut}

open ClipAccess
variable {book : PinTables}
local notation "limits" => Icc (Prod.fst (SiteEnd.point a₀)) (Prod.fst (SiteEnd.point b₀))

theorem write_front (s : Stretch k a₀.point b₀.point L R α β)
    (valid : Valid g k.after) (priorFields : Seated S V H K a₀.point b₀.point k.before book)
    (fr : FringeInput part prior v l r' T) (br : patch.Brackets l r')
    (info : Shoulders S V H L R i₀.point j₀.point α β js)
    (low : Near k.before (inward v false i₀.point) L i₀.point)
    (high : Near k.before (inward v true j₀.point) j₀.point R)
    (paid : Stations.Band ps i₀.point.1 j₀.point.1 T G)
    (earlier : ∀z : Point,z.1∉slab → z∈ClippedChain T G → z∈ClippedChain T H) :
    Attached S T G a₀.point b₀.point k.after (attach g book.front k.fresh ps).ret := by
  intro z m pos zone
  apply s.attach valid (List.Pairwise.imp (fun lt => le_of_lt lt) paid.order)
  intro out
  have skip : z.1∉slab := by
    intro hit
    rcases out with absent|away
    · exact absent ((paid.mem z).mpr ⟨m,hit⟩)
    · exact away ⟨(low.le s.before).trans hit.1,hit.2.trans (high.le s.before)⟩
  obtain ⟨was,oldZone,_⟩ := fr.pin_frame br (earlier _ skip m) m zone skip
  exact s.stable (info.front oldZone skip) (priorFields.front z was pos oldZone)

theorem write_back (s : Stretch k a₀.point b₀.point L R α β)
    (valid : Valid g k.after) (cv : Cover hist prior k.before)
    (priorFields : Seated S V H K a₀.point b₀.point k.before book)
    (fr : FringeInput part prior v l r' T) (yes : Supplied phase v prior tab js)
    (model : model_) (rev : Opposite (K:=K) tab ss.bands)
    (domain : ∀x∈limits,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (info : Shoulders S V H L R i₀.point j₀.point α β js)
    (sorted : Ascending qs)
    (paid : ∀z,z∈qs ↔ z∈ClippedChain S N ∧ OnJobs js z.1)
    (earlier : ∀z : Point,OffJobs js z.1 → z∈ClippedChain S N → z∈ClippedChain S K)
    (bounds : ∀h∈js, L.1≤h.lo ∧ h.hi≤R.1) :
    Attached T S N a₀.point b₀.point k.after (attach g book.back k.fresh qs).ret := by
  intro z m pos zone
  apply s.attach valid sorted
  intro out
  have absent : z∉qs := by
    intro mem
    obtain ⟨h,mh,col⟩ := ((paid _).mp mem).2
    exact out.elim (fun no => no mem) (fun away =>
      away ⟨(bounds _ mh).1.trans col.1,col.2.trans (bounds _ mh).2⟩)
  · have free : Avoids js z.1 := by
      intro j mem rng
      exact absent ((paid z).mpr ⟨m,j,mem,rng⟩)
    have was := earlier z (fun j mem h => free j mem (Ioo_subset_Icc_self h)) m
    obtain ⟨lo,hi,_⟩ := frame patch
    obtain ⟨oldZone,support⟩ := former yes fr model rev lo hi (by rw [lo,hi];exact domain)
      pos m zone was free
    have saved := priorFields.back z was pos oldZone
    by_cases hit : z.1∈Ioo L.1 R.1
    · have inside := s.interior hit
      have lim := support.resolve_right (not_or.mpr ⟨inside.1.ne',inside.2.ne⟩)
      exact s.unmoved (fun _ h => cv.tidy h) (Ioo_subset_Icc_self hit)
        (info.rear yes fr model lim free hit) saved
    · exact s.stable hit saved

end Spine
end DCH.Merger.ReversePatch
