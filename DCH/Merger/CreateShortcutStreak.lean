module

public import DCH.Merger.ShortcutRuns
import Mathlib.Tactic

/-! The represented streak provides the marker order and the coverage
certificate. Each old hidden run supplies at most three cached inputs. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.CreateShortcuts
open Set Overlay MarkerGap ShortcutRuns
open ShortcutGuardScan (Increasing)
open scoped Classical

def marks (runs : List (Point×Point)) := runs.flatMap (fun m => [m.1,m.2])
def intervals (runs : List (Point×Point)) := runs.map (fun m => (m.1.1,m.2.1))
def streak (G : List CutGuard) (runs : List (Point×Point)) (blocks : List Block) : Result :=
  let out := create G (marks runs) (columns blocks) (intervals runs)
  {out with cost := out.cost+5*runs.length+4*blocks.length}

theorem marks_length (runs : List (Point×Point)) : (marks runs).length=2*runs.length := by
  induction runs with
  | nil => rfl
  | cons m runs ih => change (marks runs).length+1+1=2*(runs.length+1);omega

theorem mark_ends (runs : List (Point×Point)) (x : ℝ) :
    (∃p∈(marks runs).toFinset,p.1=x) ↔ AtEnd (intervals runs) x := by
  simp only [marks,intervals,AtEnd,List.mem_toFinset,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem marks_order (runs : List (Point×Point)) (sorted : (intervals runs).Pairwise (fun l r => l.2≤r.1))
    (width : ∀m∈runs,m.1.1≤m.2.1) : Increasing (marks runs) := by
  induction runs with
  | nil => exact .nil
  | cons m runs ih =>
    have s := List.pairwise_cons.mp sorted
    have own := width m List.mem_cons_self
    have tail := ih s.2 (fun q h => width q (.tail _ h))
    change (_::_::marks runs).Pairwise _
    apply List.pairwise_cons.mpr;refine ⟨?_,List.pairwise_cons.mpr ⟨?_,tail⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact own
      · obtain ⟨j,jg,pm⟩ := List.mem_flatMap.mp h
        have next := s.1 (j.1.1,j.2.1) (List.mem_map_of_mem (f:=fun q : Point×Point => (q.1.1,q.2.1)) jg)
        have lower : m.2.1≤j.1.1 := next
        simp only [List.mem_cons,List.not_mem_nil,or_false] at pm;rcases pm with rfl|rfl
        · exact own.trans lower
        · exact (own.trans lower).trans (width j (.tail _ jg))
    · intro p h
      obtain ⟨j,jg,pm⟩ := List.mem_flatMap.mp h
      have lower : m.2.1≤j.1.1 := s.1 (j.1.1,j.2.1) (List.mem_map_of_mem (f:=fun q : Point×Point => (q.1.1,q.2.1)) jg)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pm;rcases pm with rfl|rfl
      · exact lower
      · exact lower.trans (width j (.tail _ jg))

theorem streak_correct {S T : Finset Point} {H : Finset Shortcut} (G : List CutGuard) (runs : List (Point×Point))
    (blocks : List Block) (parts : List (List Point)) (stored : Extents T H G) (compressed : Fits G blocks parts)
    (gaps : List (MarkerGap S T H)) (records : gaps.map (fun g => (g.lo,g.hi))=runs)
    (lo hi : ℝ) (tile : ColumnTiling lo hi (intervals runs))
    (sorted : (data parts).Pairwise (fun p q => p.1<q.1))
    (window : ∀m∈gaps,∀p,p.1∈m.slab → (p∈data parts ↔ p∈upperVertices T))
    (active : ∀s∈H,s.effective T ∧ s.Local (upperClosure S) (upperClosure T))
    (separate : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let o := streak G runs blocks
    let E := (marks runs).toFinset
    o.family=renewed gaps.toFinset E ∧
    (∀ k∈o.family,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
    (o.family : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) ∧
    (∀p∈E,p∈frontier (clippedRegion (upperClosure T) H) → p∈frontier (clippedRegion (upperClosure T) o.family)) ∧
    Four T o.family E ∧ o.cost≤16*blocks.length+12*runs.length+6*G.length+3 ∧ Sources o G gaps E := by
  have coords : gaps.map (fun m => (m.lo.1,m.hi.1))=intervals runs := by simp [←records,intervals,List.map_map,Function.comp_def]
  have ord : gaps.Pairwise (fun l r => l.hi.1≤r.lo.1) := List.pairwise_map.mp (coords ▸ tile.ordered)
  have wd (g) (hg : g∈gaps) := (tile.member (coords ▸ List.mem_map_of_mem hg)).2.1
  have sortedMarkers := marks_order runs tile.ordered (fun m mem => (tile.member (List.mem_map_of_mem mem)).2.1)
  have both (g) (mem : g∈gaps) : g.lo∈marks runs ∧ g.hi∈marks runs := by
    have pair : (g.lo,g.hi)∈runs := records ▸ List.mem_map_of_mem mem
    exact ⟨List.mem_flatMap.mpr ⟨_,pair,by simp⟩,List.mem_flatMap.mpr ⟨_,pair,by simp⟩⟩
  have outside (g) (mg : g∈gaps) (p) (pm : p∈marks runs) : p.1∉g.slab := by
    exact outside_gap tile.ordered (fun _ m => (tile.member m).2.1)
      ((mark_ends _ _).mp ⟨p,List.mem_toFinset.mpr pm,rfl⟩) (coords ▸ List.mem_map_of_mem mg)
  have cov := tile.covers (gs:=gaps) (marks runs).toFinset (mark_ends runs) (fun _ mem => coords ▸ mem)
  have compressedRun (g) (mem : g∈gaps) := (compressed.runs stored (marks runs) g (both g mem)).cut.trans
    (congrArg cutRun (eligible_window g _ _ sorted (window g mem)))
  obtain ⟨equiv,local_,disj,front,spacing,cost,channels⟩ := create_by_runs G (marks runs) (columns blocks) gaps stored sortedMarkers
    (sorted.sublist compressed.sublist) ord wd compressedRun active separate outside
  rw [coords] at equiv local_ disj front spacing cost channels
  have lens : gaps.length=runs.length := by simpa only [List.length_map] using congrArg List.length records
  have sizes := compressed.length
  rw [marks_length,lens] at cost
  refine ⟨equiv,local_,disj,front,spacing cov,?_,⟨channels.sub,channels.kept,channels.chords,channels.order⟩⟩
  change (create G (marks runs) (columns blocks) (intervals runs)).cost+5*runs.length+4*blocks.length≤_
  omega

end DCH.Merger.CreateShortcuts
