module

public import DCH.Merger.SearchSpineExecute
public import DCH.Merger.SearchSpineSides
public import DCH.Merger.CreateForwardWings
public import DCH.Merger.ReestablishOwnedPieces
import Mathlib.Tactic

/-! Relate two passes on a local window to the interleaved order before and after publication. -/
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

theorem shuffle₂ {us vs ws xs ys zs : Tape}
    (a : us.Perm (ws++xs)) (b : vs.Perm (ys++zs)) :
    (us++vs).Perm ((ws++ys)++(xs++zs)) := by
  have p := a.append b
  rw [List.append_assoc] at p ⊢
  exact p.trans ((List.perm_append_comm_assoc ..).append_left _)

theorem shuffle {us vs ws xs ys zs a b c : Tape}
    (p : a.Perm (us++xs)) (q : b.Perm (vs++ys)) (r : c.Perm (ws++zs)) :
    (a++(b++c)).Perm ((us++(vs++ws))++(xs++(ys++zs))) :=
  shuffle₂ p (shuffle₂ q r)

theorem segments (same : prior.blocks=hd.blocks++(md.blocks++tl.blocks))
    (one : Cover part.before hd xs) (two : Cover part.live md ys)
    (three : Cover part.after tl zs) : Cover hist prior (xs++(ys++zs)) := by
  refine ⟨one.1.append (two.1.append three.1),?_⟩
  have slots := congrArg Sites.slots part.same
  simp only [Sites.slots_append] at slots
  rw [slots,held,same,flat_append,flat_append,List.map_append,List.map_append]
  exact shuffle one.2 two.2 three.2

theorem terminalKey (s : Sites table u w) :
    s.rowKeys.foldl (fun _ r => r.1) (ownerKey u)=ownerKey w := by
  induction s with
  | done => rfl
  | step _ _ ih => exact ih

theorem frame (patch : ArchivePatch part ss written) :
    u.point=a₀.point ∧ w.point=b₀.point ∧
    ss.slots=part.before.slots++(patch.window.live.slots++part.after.slots) := by
  refine ⟨key_point patch.initial,key_point ?_,?_⟩
  · rw [←terminalKey patch.window.after,←terminalKey patch.old.back,patch.highOwner,patch.suffixKeys]
  · rw [congrArg Sites.slots patch.window.same,Sites.slots_append,Sites.slots_append,
      patch.prefixSlots,patch.suffixSlots,patch.old.prefix_eq,patch.old.suffix_eq,
      Sites.slots_append,Sites.slots_append,Margin.slots,Margin.slots,List.append_nil,List.nil_append]

end Spine
end DCH.Merger.ReversePatch
