module

public import DCH.Merger.SearchSpineDepart
public import DCH.Merger.SearchSpineRelabel
import Mathlib.Tactic

/-! The replies of the crossing batch lie strictly inside the
replaced link interval. In particular neither endpoint of a retained
link receives a reply, even if the guard itself was lost. -/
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

open ReverseJobs
variable {lo hi : Point}

theorem Window.kept_outside
    (win : Window a₀.point b₀.point i₀.point j₀.point
      (inward v false i₀.point) (inward v true j₀.point) k)
    (phase : PhaseStream patch arr phaseWork)
    (reached : patch.old.Reached lo hi) (left_ : v.leftEnd=some lo) (right_ : v.rightEnd=some hi)
    (mx : x∈kept k) (mem : c∈interior patch.window.live) :
    x.2.1.1<c.1 ∨ c.1<x.1.1 := by
  obtain ⟨a,b,front,old,last,p,q⟩ := win.located
  have line := front.append (old.append last)
  have rng := interior_range mem
  rw [patch.lowColumn,patch.highColumn] at rng
  have basic := interior_between phase mem
  rcases List.mem_append.mp mx with m|m
  · left
    apply (front.bounds m).2.2.trans_lt
    rcases reached.1 with eq|lt
    · rw [eq] at rng
      exact (p.le line).trans_lt rng.1
    · rw [inward_left left_ lt] at p
      exact (p.strict line).trans_le basic.1
  · right
    apply lt_of_lt_of_le _ (last.bounds m).1
    rcases reached.2 with eq|lt
    · rw [eq] at rng
      exact rng.2.trans_le (q.le line)
    · rw [inward_right right_ lt] at q
      exact basic.2.trans_lt (q.strict line)

theorem Window.kept_off
    (win : Window a₀.point b₀.point i₀.point j₀.point
      (inward v false i₀.point) (inward v true j₀.point) k)
    (phase : PhaseStream patch arr phaseWork)
    (reached : patch.old.Reached lo hi) (left_ : v.leftEnd=some lo) (right_ : v.rightEnd=some hi)
    (mx : x∈kept k) :
    x.1∉interior patch.window.live ∧ x.2.1∉interior patch.window.live := by
  have wide : x.1.1<x.2.1.1 := by
    obtain ⟨_,_,l,m,r,_⟩ := win.located
    exact ((l.append (m.append r)).bounds (before_subset k mx)).2.1
  have away := fun {p} m => win.kept_outside phase reached left_ right_ mx (c:=p) m
  constructor
  · intro m
    exact (away m).elim wide.asymm (lt_irrefl _)
  · intro m
    exact (away m).elim (lt_irrefl _) wide.asymm

end Spine
end DCH.Merger.ReversePatch
