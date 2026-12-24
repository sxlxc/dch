module

public import DCH.Merger.SearchSpineFrame
import Mathlib.Tactic

/-! A publication changes one interval of the interleaved list. Its two endpoint links are the ones reached by following guard pointers. -/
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

variable {left right : Bool}

theorem shape (patch : ArchivePatch part ss written)
    (same : prior.blocks=hd.blocks++(md.blocks++tl.blocks))
    (rim : Border i₀.point j₀.point left right hd.blocks tl.blocks (flat rev.blocks) zs) :
    ∃k : Cut, Cover hist prior k.before ∧ Cover ss rev k.after ∧
      Window a₀.point b₀.point i₀.point j₀.point left right k ∧
      k.fresh.Perm (patch.window.live.slots++zs.map ready) ∧ Ordered (zs.map ready) := by
  obtain ⟨X,front⟩ := cover part.before hd
  obtain ⟨Y,inner⟩ := cover part.live md
  obtain ⟨Z,back⟩ := cover part.after tl
  have before := segments same front inner back
  obtain ⟨a,f,g,b,pre,post,sameL,sameR,l,r,image⟩ := rim
  have oldL := front.2
  have oldR := back.2
  rw [held,sameL] at oldL
  rw [held,sameR] at oldR
  obtain ⟨u₀,A,F,rfl,oneL,twoL,nearL,keepL⟩ := l.split front.1 oldL
  obtain ⟨w₀,B,G,rfl,twoR,oneR,nearR,keepR⟩ := r.split back.1 oldR
  obtain ⟨result,after⟩ := cover ss rev
  have line := after.1
  have perm := after.2
  obtain ⟨first,last,slots⟩ := frame patch
  rw [first,last] at line
  rw [slots,held,image,List.map_append,List.map_append (l₁:=zs)] at perm
  have order := back_sorted (layout ss rev).sorted
  rw [image,List.map_append,List.map_append (l₁:=zs)] at order
  have ord : Ordered (zs.map ready) :=
    (List.pairwise_append.mp (List.pairwise_append.mp order).2.1).1
  have parts := perm.trans
    (shuffle keepL (List.Perm.refl (patch.window.live.slots++zs.map ready)) keepR).symm
  obtain ⟨fresh,eq,emit⟩ := oneL.keepFrame oneR line parts
  let k : Cut := ⟨A,F++(Y++G),fresh,B⟩
  refine ⟨k,?_,?_,⟨u₀,w₀,oneL,twoL.append (inner.1.append twoR),oneR,
    nearL.enlarge ?_,nearR.enlarge ?_⟩,emit,ord⟩
  · simpa only [k,Cut.before,List.append_assoc] using before
  · change Cover ss rev (A++(fresh++B))
    rw [←eq]
    exact after
  · intro x m
    simp only [k,Cut.before,List.mem_append]
    exact .inr (.inl (.inl m))
  · intro x m
    simp only [k,Cut.before,List.mem_append]
    exact .inr (.inl (.inr (.inr m)))

end Spine
end DCH.Merger.ReversePatch
