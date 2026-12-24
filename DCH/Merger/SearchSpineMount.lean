module

public import DCH.Merger.SearchSpineStep
import Mathlib.Tactic

/-! Initial list construction includes the two stream walks. Subsequent shortcut renewals retain the resident list at no traversal cost. -/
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

open Historical.Preserves
variable {N M : Finset Shortcut} {g : Links.Store}
  {x₀ y₀ : SiteEnd S T M} {fwd : Sites table x₀ y₀}
  {opp : Opposite (K:=N) tab fwd.bands}

theorem Resident.transfer {A B : Finset Point} {newTable : CandidateTable A}
    {newTab : CandidateTable B} {l r : SiteEnd A B M} {path : Sites newTable l r}
    {other : Opposite (K:=N) newTab path.bands}
    (valid : Resident g ss rev) (front : path.slots=ss.slots)
    (back : flat other.blocks=flat rev.blocks) : Resident g path other := by
  obtain ⟨xs,old,thread⟩ := valid
  obtain ⟨ys,new⟩ := cover path other
  have order := new.2
  rw [front,held,back] at order
  have eq := new.1.sorted.det old.1.sorted (order.trans old.2.symm)
  exact ⟨xs,eq ▸ new,thread⟩

theorem carry (valid : Resident g ss rev) (front : fwd.slots=ss.slots)
    (back : opp.blocks.map heldCode=rev.blocks.map heldCode) :
    Resident g fwd opp ∧ credit fwd opp=credit ss rev := by
  refine ⟨valid.transfer front (same back),?_⟩
  simp only [credit,count,held,front,same back]

def Mount (s : Sites table u w) (r : Opposite (K:=K) tab s.bands) (g : Links.Store) (work : ℕ) :=
  ∃ticks,Build (rows s).ret (hook r.blocks).ret g ticks ∧
    work=(rows s).time+(hook r.blocks).time+ticks+4

theorem mount (s : Sites table u w) (r : Opposite (K:=K) tab s.bands) :
    ∃g work,Mount s r g work ∧ Resident g s r := by
  obtain ⟨g,t,run,ok,_⟩ := create s r
  refine ⟨g,_,⟨t,?_,rfl⟩,ok⟩
  rwa [(rows_read _).1,(hook_read _).1]

theorem Mount.paid (run : Mount ss rev g t) (vol : ArchiveSpace.volume ss rev≤12*n)
    (src : S.card+T.card≤n) : t+credit ss rev≤8892*n+41 := by
  obtain ⟨ticks,⟨zs,time,merge,rfl,rfl⟩,rfl⟩ := run
  obtain ⟨length,perm⟩ := merge.paid
  have size := perm.length_eq
  rw [(rows_read _).1,(hook_read _).1,(prepare _).1,(prepare _).1,
    List.length_append,List.length_map,List.length_map] at size
  have price := (Links.insert_time Links.empty none none zs)
  have records := volume_flat rev.blocks
  have used := (count_le ss rev).trans vol
  have columns := columnPotential_le S T
  rw [(rows_read _).1,(hook_read _).1,(rows_read _).2,(hook_read _).2,(prepare _).2,(prepare _).2]
  simp only [credit,count,held,List.length_map] at used ⊢
  unfold ArchiveSpace.volume at vol
  omega

end Spine
end DCH.Merger.ReversePatch
