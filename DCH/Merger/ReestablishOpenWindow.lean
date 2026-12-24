module

public import DCH.Merger.ReestablishJoinRun
import Mathlib.Tactic

/-! Reuse both old open splitter arrays at a join. Each handle copies its
bounds and caches the two extremal keys. The original key accessor and
backing remain shared, independently of the size of either opening. -/

@[expose] public section
noncomputable section
namespace DCH.SplitterJoin

def Ends.ofWindow {α} : Window α → Ends α
  | ⟨_,_,0⟩ => empty
  | ⟨f,i,n+1⟩ => ⟨.window ⟨f,i,n+1⟩,some (f i),some (f (i+n)),n+1,
    by simp [Rope.items,Window.from_left],by simp [Rope.items,Window.from_right],by simp [Rope.items,Window.items]⟩

theorem Ends.ofWindow_items {α} (w : Window α) : (ofWindow w).tree.items=w.items := by
  obtain ⟨f,i,n⟩ := w
  cases n <;> rfl

end DCH.SplitterJoin
namespace DCH.Merger
open OracleArray TreeSplitter SplitterJoin
variable {S T : Finset Point} {G : Finset Shortcut}

def candidateWindow (s : Slice (SiteInput S)) : SplitterJoin.Window ℝ :=
  ⟨fun i => (s.data[i]?.map fun u => u.p.1).getD 0,s.first,s.size⟩

theorem candidateWindow_keys (s : Slice (SiteInput S)) : (candidateWindow s).items=s.items.map (fun u => u.p.1) := by
  apply List.ext_getElem
  · simp [candidateWindow,SplitterJoin.Window.items]
  · intro i h j
    have live : i<s.size := by simpa only [candidateWindow,SplitterJoin.Window.items,List.length_ofFn] using h
    have idx : s.first+i<s.data.size := by have := s.bound; unfold Slice.size at live; omega
    simp [candidateWindow,SplitterJoin.Window.items,Array.getElem?_eq_getElem idx]
    rw [s.atIndex i live]; rfl

def OpenBoundary.window {p q : SiteEnd S T G} {table : CandidateTable S} (saved : Archived table p q) : OpenBoundary saved := by
  let w := candidateWindow saved.saved.rows
  have items := (Ends.ofWindow_items w).trans (candidateWindow_keys saved.saved.rows)
  exact ⟨⟨Ends.ofWindow w,items ▸ List.pairwise_map.mpr saved.valid.1.ordered⟩,items⟩

def OpenBoundary.windowReads {p q : SiteEnd S T G} {table : CandidateTable S} (saved : Archived table p q) : ℕ :=
  if saved.saved.rows.size=0 then 0 else 2

theorem OpenBoundary.window_reads {a b c d : SiteEnd S T G} {table : CandidateTable S} (lo : Archived table a b) (hi : Archived table c d) :
    windowReads lo+windowReads hi≤4 := by simp only [windowReads]; split <;> split <;> decide

end DCH.Merger
