module

public import DCH.Merger.SearchSpineInterior
import Mathlib.Tactic

/-! Every interior crossing returned by the phase is within the
working guards. Fusion may remove a cut but never invents a new
right boundary. -/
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

local notation "Band" => SiteBand S T H
variable {bs : List (SiteBand S T H)} {z₀ : SiteBand S T H} {margins : BandMargins S T H}

theorem put_ends (f : Band) (m : z₀∈SiteBand.put f bs) :
    z₀.hi=f.hi ∨ z₀.hi∈bs.map SiteBand.hi := by
  unfold SiteBand.put at m
  split at m
  · rcases List.mem_cons.mp m with rfl|later
    · right; exact List.mem_cons_self
    · exact .inr (.tail _ (List.mem_map_of_mem later))
  · rcases List.mem_cons.mp m with rfl|later
    · exact .inl rfl
    · exact .inr (List.mem_map_of_mem later)

theorem fused_ends (m : z₀∈SiteBand.fuse bs) : z₀.hi∈bs.map SiteBand.hi := by
  induction bs generalizing z₀ with
  | nil => cases m
  | cons f bs ih =>
    change z₀∈SiteBand.put f.normalize (SiteBand.fuse bs) at m
    rcases put_ends f.normalize m with eq|found
    · have same : f.normalize.hi=f.hi := by
        cases f with | ordinary f => cases f <;> rfl | reversed => rfl
      exact List.mem_cons.mpr (.inl (eq.trans same))
    obtain ⟨a,mem,id⟩ := List.mem_map.mp found
    exact .tail _ (id ▸ ih mem)

theorem front_ends (m : Margin i₀ j₀) (ok : margins.Left m)
    (mem : z₀∈margins.front) : z₀.hi=j₀.point.1 := by
  cases m with
  | same =>
    change margins.left=none at ok
    simp [BandMargins.front,ok] at mem
  | inverted e f =>
    obtain ⟨a,k,_,eq⟩ := ok
    simp only [BandMargins.front,eq,List.mem_singleton] at mem
    subst z₀
    exact k.reverse_column

theorem back_ends (m : Margin i₀ j₀) (ok : margins.Right m)
    (mem : z₀∈margins.back) : z₀.hi=j₀.point.1 := by
  cases m with
  | same =>
    change margins.right=none at ok
    simp [BandMargins.back,ok] at mem
  | inverted e f =>
    obtain ⟨a,k,same,eq⟩ := ok
    simp only [BandMargins.back,eq,List.mem_singleton] at mem
    subst z₀
    exact congrArg Prod.fst same

theorem record_ends {z : SiteEnd S T H} (mem : z∈ss.records) :
    ∃b∈ss.bands,b.hi=z.point.1 := by
  induction ss with
  | done => cases mem
  | step cell tail ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,List.mem_cons_self,by cases cell <;> rfl⟩
    obtain ⟨f,m,h⟩ := ih later
    exact ⟨_,.tail _ m,h⟩

theorem interior_between (phase : PhaseStream patch arr phaseWork)
    (mem : c∈interior patch.window.live) : c.1∈Icc i₀.point.1 j₀.point.1 := by
  obtain ⟨z,m,key⟩ := List.mem_filterMap.mp (interior_right mem)
  have eq : z.point=c := by
    cases z with
    | selected => simp [crossingOf,ownerKey] at key
    | equality => simpa [crossingOf,ownerKey,SiteEnd.point] using key
  obtain ⟨f,hf,hit⟩ := record_ends m
  rw [phase.closed,BandMargins.close] at hf
  have yr := fused_ends hf
  rw [hit,eq] at yr
  obtain ⟨b,h,bound⟩ := List.mem_map.mp yr
  simp only [List.mem_append] at h
  rcases h with (front|mid)|back
  · rw [←bound,front_ends _ phase.leftSource front]
    exact ⟨le_rfl,part.live.order⟩
  · obtain ⟨_,l,w,r⟩ := phase.tiling.restrictions b mid
    rw [←bound]
    exact ⟨l.trans w.le,r⟩
  · have high := (interior_range mem).2
    rw [patch.highColumn,←bound,back_ends _ phase.rightSource back] at high
    exact high.false.elim

end Spine
end DCH.Merger.ReversePatch
