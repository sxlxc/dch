module
public import DCH.Unified.Merger.SpineFront.PassageTurns
import Mathlib.Tactic

/-! The open interval between the two selected guards consists exactly of the marked vertices. A live endpoint of the original line cannot cross either guard. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage

variable {τ : Params} {p lo hi l r v w : Loc} {vs pre tail lane old : List Loc}
  {c : Cut} {x : Data} {d : Bool} {J : Inputs}

theorem range {T : Finset Point} {k : Shortcut}
    (chain : lane.map (Loc.eval τ) = UpperChain T)
    (test : ∀ u ∈ lane, u.shortcut = some c.addr ↔ high τ k u)
    (owner : p.shortcut = some c.addr)
    (west : On p false lane l) (east : On p true lane r) :
    Covers τ lane c l r ∧
    (∀ z ∈ lane, abscissa τ z ≤ abscissa τ l → k.height (abscissa τ z) ≤ (z.eval τ).2 → l = z) ∧
    (∀ z ∈ lane, abscissa τ r ≤ abscissa τ z → k.height (abscissa τ z) ≤ (z.eval τ).2 → r = z) := by
  obtain ⟨l',u,first,fw,one⟩ := west
  obtain ⟨w,r',last,lw,two⟩ := east
  change l' = l at one
  change r' = r at two
  subst l' r'
  have we : l.shortcut ≠ p.shortcut ∧ u.shortcut = p.shortcut := fw
  have ea : w.shortcut = p.shortcut ∧ r.shortcut ≠ p.shortcut := lw
  have ul := (test u first.mem.2).mp (we.2.trans owner)
  have wr := (test w last.mem.1).mp (ea.1.trans owner)
  have nl : l.shortcut ≠ some c.addr := fun e => we.1 (e.trans owner.symm)
  have nr : r.shortcut ≠ some c.addr := fun e => ea.2 (e.trans owner.symm)
  have left : ¬high τ k l := fun h => nl ((test l first.mem.1).mpr h)
  have right : ¬high τ k r := fun h => nr ((test r last.mem.2).mpr h)
  have pair := first.eval chain
  have pair' := last.eval chain
  have vertex (u) (mu : u ∈ lane) : u.eval τ ∈ upperVertices T := by
    rw [←mem_upperChain,←chain]
    exact List.mem_map_of_mem mu
  have inc := upperChain_increasing T
  rw [←chain,List.pairwise_map] at inc
  have same {x y : Loc} (mx : x ∈ lane) (my_ : y ∈ lane) (eq : abscissa τ x = abscissa τ y) : x = y :=
    List.inj_on_of_nodup_map ((List.pairwise_map.mpr (show ordered τ lane from inc) :
      (lane.map (abscissa τ)).Pairwise (· < ·)).imp (fun lt => ne_of_lt lt)).nodup mx my_ eq
  have end_ (z) (mz : z ∈ lane) (le : abscissa τ r ≤ abscissa τ z)
      (wk : k.height (abscissa τ z) ≤ (z.eval τ).2) : r = z := by
    rcases le.eq_or_lt with e | lt
    · exact same last.mem.2 mz e
    exact (right (SpliceView.above_intermediate k pair'.2.2.1 lt pair'.1.1
      (vertex _ mz).1 pair'.2.1 (le_of_lt wr) wk)).elim
  refine ⟨⟨first.mem.1,last.mem.2,nl,nr,inc,?_⟩,?_,end_⟩
  · have ur : abscissa τ u < abscissa τ r := by
      by_contra! bad
      have eq := end_ u first.mem.2 bad (le_of_lt ul)
      exact right (by rw [eq];exact ul)
    intro z mz
    exact (test _ mz).trans (fence_interval vertex first.mem.1 last.mem.2 left right
      ⟨u,first.mem.2,pair.2.2.1,ur,ul⟩
      (.inr ⟨u,first.mem.2,pair.2.2.1,ul,fun v mv h g =>
         (g.not_ge (pair.2.2.2 _ (vertex _ mv) h)).elim⟩)
      (.inr ⟨w,last.mem.1,pair'.2.2.1,wr,fun v mv h g =>
         (not_le.mpr h (pair'.2.2.2 _ (vertex _ mv) g)).elim⟩) _ mz)
  intro z mz le wk
  rcases le.eq_or_lt with e | lt
  · exact same first.mem.1 mz e.symm
  exact (left (SpliceView.above_intermediate k lt pair.2.2.1
    (vertex _ mz).1 pair.2.1.1 pair.1 wk (le_of_lt ul))).elim


end Passage
end DCH.Unified.Merger.SpineFront
