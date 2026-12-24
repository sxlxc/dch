module

public import DCH.Merger.SearchSpineRead
public import DCH.Merger.SearchSpineAgreement
import Mathlib.Tactic

/-! Run the interleaved list update during the two certificate passes. The extra account pays for collecting, merging, unlinking, freeing and installing records. ProcessCore and the margin operations already belong to the second pass. -/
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

open PointerMachine
variable {src : PacketStream PhaseRef} {fee : ℕ}
variable {g h : Links.Store} {ll rr : Links.Ref}

/-- The additional work uses the visited core and the handle stream
emitted during the same boundary action. The two directions are those
of the old guard classifications. The last nine units cover the tests
and dispatch. -/
def Update (patch : ArchivePatch part ss written) (v : SpliceView)
    (prior : Opposite (K:=K) source hist.bands)
    (back : ColumnArray (UpperChain T)) (tab : CandidateTable T)
    (read : GuardAccess) (fetch : ReadCross) (blocks : List (HeldSegment S K tab))
    (src : PacketStream PhaseRef) (fee : ℕ)
    (g : Links.Store) (ll rr : Links.Ref) (h : Links.Store) (time : ℕ) :=
  let tips := boundaryPackets fetch i₀.point j₀.point src.bands
  ∃core ticks estimate emitted work,
    CoreCall K S tab fetch back src core ticks ∧
    Output v read i₀.point j₀.point prior.blocks tips.ret.1 tips.ret.2 core blocks estimate emitted ∧
    fee=ticks+(tips.time+estimate) ∧
    Exec g ll rr (inward v false i₀.point) (inward v true j₀.point)
      (rows patch.window.live).ret emitted h work ∧
    time=(rows patch.window.live).time+(hook core).time+work+9

theorem step (initial : Resident g hist prior)
    (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks)
    (actual : SecondCall v i₀.point j₀.point prior.blocks read tab fetch back src blocks fee)
    (start : ll=atGuard b₀.point i₀.point) (stop : rr=atGuard b₀.point j₀.point) :
    ∃h time,Update patch v prior back tab read fetch blocks src fee g ll rr h time ∧ Resident h ss rev ∧
      time+credit ss rev≤credit hist prior+48*patch.window.live.records.length+
        22368*phaseWork+8592*v.fresh.length+4114144 := by
  obtain ⟨encode,core,last,lookup,steps,ticks,estimate,_,scan,ends,located,cost⟩ := pass
  obtain ⟨_,_,_,expected,proof,le⟩ := predicted ends
  obtain ⟨actualCore,spent,_,process,⟨expense,action,rfl⟩,rfl⟩ := actual
  obtain ⟨emitted,run⟩ := output action
  obtain ⟨hd,md,tl,same,_⟩ := part.cut_archive prior
  rw [part.before.spans_blocks hd,part.after.spans_blocks tl] at located
  obtain ⟨planned,price⟩ := border (layout hist prior) part.live.order same proof located
  obtain ⟨rim,_⟩ := border (layout hist prior) part.live.order same run located
  have exactCore := run.inner.trans proof.inner.symm
  have exactTape := rim.unique planned
  subst actualCore expected
  obtain ⟨k,before,after,interval,image,sorted⟩ := shape patch same rim
  obtain ⟨old,cov,valid⟩ := initial
  rw [cov.unique before] at valid
  have main := forward_sorted patch.window.live
  rw [←ordinary patch.window.live] at image main
  obtain ⟨h,work,exec,post,bill⟩ := execute interval valid after.1.sorted main sorted image
  let total := (rows patch.window.live).time+(hook core.blocks).time+work+9
  refine ⟨h,total,⟨core.blocks,spent,expense,emitted,work,process,run,rfl,?_,rfl⟩,
    ⟨k.after,after,post⟩,?_⟩
  · rw [start,stop,(rows_read _).1]
    exact exec
  · have handles := core_size scan
    have links := core_links scan
    have slots := patch.window.live.slots_le
    rw [before.length,after.length] at bill
    unfold total credit
    rw [(rows_read _).2,(hook_read _).2]
    omega

end Spine
end DCH.Merger.ReversePatch
