module

public import DCH.Merger.PayloadRanks
import Mathlib.Tactic

/-! Cut the cursor ranges in constant work at a supplied physical offset.
The equality with the absolute numerical rank is a proof field. The two
child descriptors share the original array unchanged. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay.AlignedArray
open Set
variable {L : List Point} {l r : ℝ}

def splitAtRank (s : AlignedArray L l r) (sort : L.Pairwise fun a b => a.1<b.1)
    (x : ℝ) (j : ℕ) (inSite : x ∈ Icc l r) (rank : j=s.store.index x) : Cut L l x r := by
  let k := firstAt s.store j x
  have kval : k=s.store.firstEdge x := by simpa only [k,rank] using firstAt_value s.store x
  let left := s.store.range sort l x inSite.1 (s.valid _ ⟨le_rfl,s.width⟩) (s.valid _ inSite)
  let right := s.store.range sort x r inSite.2 (s.valid _ inSite) (s.valid _ ⟨s.width,le_rfl⟩)
  have first : s.range.first=left.first := s.range.first_eq left
  have past : s.range.past=right.past := s.range.past_eq right
  let a : Range L l x := ⟨s.range.first,j,by rw [first,rank]; exact left.bounds,s.range.earlier,by rw [rank]; exact left.beforeEnd⟩
  let b : Range L x r := ⟨k,s.range.past,by rw [kval,past]; exact right.bounds,
    fun i hi => by rw [kval]; exact right.earlier i hi,s.range.beforeEnd⟩
  exact ⟨⟨s.store,a,inSite.1,fun y hy => s.valid _ ⟨hy.1,hy.2.trans inSite.2⟩⟩,
    ⟨s.store,b,inSite.2,fun y hy => s.valid _ ⟨inSite.1.trans hy.1,hy.2⟩⟩,s.store.interpolate j x,4⟩

end DCH.Merger.Overlay.AlignedArray
