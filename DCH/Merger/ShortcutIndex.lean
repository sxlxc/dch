module

public import DCH.Merger.CreateShortcutStreak
public import DCH.Merger.ClippedCreation
import Mathlib.Tactic

/-! Publish the sorted extent index and persistent vertex-owner records.
The merge preserves moving retained extents and computes the new extents
from the actual input endpoints of each new chord. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.CreateShortcuts
open Set Overlay MarkerGap
open ShortcutGuardScan (Ordered)
open scoped Classical

def startBefore (g k : CutGuard) := decide (g.lo≤k.lo)
def Result.index (o : Result) := o.saved.merge (o.newCuts.map CutGuard.fromVertices) startBefore

private theorem merge_ordered (L R : List CutGuard) (ll : Ordered L) (rr : Ordered R)
    (cross : ∀g∈L,∀k∈R,g.hi<k.lo ∨ k.hi<g.lo) : Ordered (L.merge R startBefore) := by
  match L,R with
  | [],_ => simpa using rr
  | _,[] => simpa using ll
  | g::ls,k::rs =>
    rw [List.cons_merge_cons];split <;> rename_i h
    · apply List.pairwise_cons.mpr
      have lt : g.hi<k.lo := (cross g List.mem_cons_self k List.mem_cons_self).resolve_right
        (fun other => (of_decide_eq_true h : g.lo≤k.lo).not_gt (k.width.trans_lt other))
      refine ⟨?_,merge_ordered ls (k::rs) (List.pairwise_cons.mp ll).2 rr (fun u mem => cross u (.tail _ mem))⟩
      intro u mem;rw [List.mem_merge,List.mem_cons] at mem
      rcases mem with m|rfl|m
      · exact (List.pairwise_cons.mp ll).1 u m
      · exact lt
      · exact (lt.trans_le k.width).trans ((List.pairwise_cons.mp rr).1 _ m)
    · apply List.pairwise_cons.mpr
      have lt : k.hi<g.lo := (cross g List.mem_cons_self k List.mem_cons_self).resolve_left
        (fun other => h (decide_eq_true (g.width.trans other.le)))
      refine ⟨?_,merge_ordered (g::ls) rs ll (List.pairwise_cons.mp rr).2 (fun u mem j jm => cross u mem j (.tail _ jm))⟩
      intro u mem;rw [List.mem_merge,List.mem_cons] at mem
      rcases mem with (rfl|m)|m
      · exact lt
      · exact (lt.trans_le g.width).trans ((List.pairwise_cons.mp ll).1 _ m)
      · exact (List.pairwise_cons.mp rr).1 _ m
termination_by L.length+R.length

theorem Sources.index {S T H o G} {gaps : List (MarkerGap S T H)} {E : Finset Point}
    (src : Sources o G gaps E) (old : Extents T H G) (clear : ∀m∈gaps,∀p∈E,p.1∉m.slab) :
    Extents T o.family o.index := by
  let R := guarded T H E
  have info (k : Shortcut) (member : k∈o.newCuts) :
      k.extent (upperClosure T)=Icc k.left.1 k.right.1 ∧ ∀g∈o.saved,Disjoint (k.extent (upperClosure T)) (g.cut.extent (upperClosure T)) := by
    obtain ⟨m,hm,found⟩ := (src.chords k).mp member
    have spec := m.guardedCut_spec E (clear _ hm)
    dsimp only at spec
    rw [show m.guardedCut (guarded T H E)=some k from found] at spec
    obtain ⟨profile,_,_,_,apart⟩ := spec
    have inT (p) (m_ : p∈m.eligible R) : p∈upperVertices T := (mem_vertices.mp (List.mem_filter.mp m_).1).1
    exact ⟨k.extent_of_vertices (inT _ profile.left) (inT _ profile.right),fun g mg => apart _ ((src.kept _).mpr ⟨g,mg,rfl⟩)⟩
  have gap (a : CutGuard) (am : a∈o.saved) (b : CutGuard) (bm : b∈o.newCuts.map CutGuard.fromVertices) :
      a.hi<b.lo ∨ b.hi<a.lo := by
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp bm
    obtain ⟨dom,free⟩ := info k km
    have apart := free a am;rw [dom,old.geometry a (src.sub.subset am)] at apart
    by_contra! bad
    have hit : max k.left.1 a.lo∈Icc k.left.1 k.right.1 := ⟨le_max_left ..,max_le k.ordered.le bad.2⟩
    exact Set.disjoint_left.mp apart hit ⟨le_max_right ..,max_le bad.1 a.width⟩
  refine ⟨merge_ordered o.saved _ (old.order.sublist src.sub) (List.pairwise_map.mpr src.order) gap,?_,?_⟩
  · intro k;simp only [Result.index,Result.family,List.mem_merge,List.mem_map,Finset.mem_union,List.mem_toFinset]
    constructor
    · rintro (⟨g,hg,rfl⟩|hk)
      · exact ⟨g,.inl hg,rfl⟩
      · exact ⟨CutGuard.fromVertices k,.inr ⟨k,hk,rfl⟩,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      rcases hg with h|⟨k,hk,rfl⟩
      · exact .inl ⟨g,h,rfl⟩
      · exact .inr hk
  · intro g mem
    rcases List.mem_merge.mp mem with kept|new_
    · exact old.geometry _ (src.sub.subset kept)
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp new_;exact (info k hk).1

theorem Extents.mark {S T : Finset Point} {H G} (index : Extents T H G) (points : List Point) (sorted : points=UpperChain T)
    (active : ∀k∈H,k.effective T ∧ k.Local (upperClosure S) (upperClosure T))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    ApplyShortcuts.Rep S T H (cutOwners G points).1 ∧ (cutOwners G points).2≤3*points.length+2*G.length := by
  have guards := guards_of_extents G H index.members (fun g hg => (index.geometry _ hg).subset) (Subset.rfl : upperClosure T⊆_)
  have mark := cutOwners_correct G points H (sorted ▸ guards) (sorted ▸ upperChain_increasing T) index.order
  exact ⟨⟨mark.1.trans sorted,mark.2,fun k hk => (active k hk).1,fun k hk => (active k hk).2,sep⟩,cutOwners_cost G points⟩

end DCH.Merger.CreateShortcuts
