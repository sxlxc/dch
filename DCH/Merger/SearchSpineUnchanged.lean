module

public import DCH.Merger.SearchSpineKeptEnds
import Mathlib.Tactic

/-! Field agreement at the two ends of a retained cell suffices to
preserve both incidence writes. A predecessor may have changed beyond
the interval, so the proof uses only the two incident half edges. -/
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

open ReverseWing Links
variable {g h : Store} {l r' : Ref} {k : Cut} {src : PacketStream PhaseRef} {fee : ℕ}
variable {bits : SideBits} {d left right : Bool}

open Physical.PaperReplace.EqualityIndex
variable {lo hi : Point} {old now : Ref → EndRow} {reg : LostStore}
open ReverseJobs
def OffWindow (b : Point) (qs : List Point) (old now : Ref → EndRow) :=
  ∀p,p∉qs → now (atGuard b p)=old (atGuard b p)

theorem same_hits (one : Line a b xs) (two : Line c b ys)
    (vg : Valid g xs) (vh : Valid h ys) (mx : x∈xs) (my : x∈ys)
    (first : now (atGuard b x.1)=old (atGuard b x.1))
    (last : now (atGuard b x.2.1)=old (atGuard b x.2.1)) :
    hits g old x=hits h now x := by
  have ug := next_guard vg.chain one mx
  have uh := next_guard vh.chain two my
  rw [one.ref_eq mx] at ug uh first
  have live_g := (vg.live _ x).mpr ⟨mx,rfl⟩
  have live_h := (vh.live _ x).mpr ⟨my,rfl⟩
  simp only [hits,faceHit,ug.1,uh.1,first,last,localDestination,TimeM.ret_bind,edgeLimit,
    Bool.false_eq_true,↓reduceIte,ug.2,uh.2,live_g,live_h]

theorem Window.hits (win : Window a₀.point b₀.point i₀.point j₀.point
      (inward v false i₀.point) (inward v true j₀.point) k)
    (phase : PhaseStream patch arr phaseWork)
    (reached : patch.old.Reached lo hi) (left_ : v.leftEnd=some lo) (right_ : v.rightEnd=some hi)
    (before : Cover hist prior k.before) (after : Cover ss rev k.after)
    (vg : Valid g k.before) (vh : Valid h k.after)
    (agree : OffWindow b₀.point (interior patch.window.live) old now)
    (mx : x∈kept k) :
    Spine.hits g old x=Spine.hits h now x := by
  have line := after.1
  rw [(frame patch).2.1] at line
  have off := win.kept_off phase reached left_ right_ mx
  exact same_hits before.1 line vg vh (before_subset _ mx) (after_subset _ mx)
    (agree _ off.1) (agree _ off.2)

end Spine
end DCH.Merger.ReversePatch
