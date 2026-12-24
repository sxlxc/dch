module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedLive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

structure Definitions (x : Data) (a : Anchors) (b : Bool) (gone : Finset Cut) (z : Store R_win 10) :
    Prop where
  valid : ∀ d, ∀ c ∈ retainedCuts x b gone d,
    TaggedPointRow z.heap c.left.cache c.left.point ∧ TaggedPointRow z.heap c.right.cache c.right.point
  accounted : ∀ i ∈ retained x a, ∃ c ∈ retainedCuts x b gone b,
    i = c.left.cache ∨ i = c.right.cache

theorem definitions
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (part : Split z.heap g (retained x a ∪ (saved ∪ f))) (clip : Clipped r x b gone t z core g) :
    Definitions x a b gone z := by
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  constructor
  · intro d c mc
    have deck : Deck g r d ((retainedCuts x b gone d).map (scrubCut t)) := by
      by_cases eq : d = b
      · rw [retainedCuts,ite_eq_left eq,eq];exact clip.survivors
      rw [retainedCuts,ite_eq_right eq,show d = !b by cases b <;> cases d <;> first | rfl | contradiction]
      exact clip.opposite
    obtain ⟨l,r⟩ := deck.points (scrubCut t c) (List.mem_map_of_mem mc)
    exact ⟨Cut.tagged (part.read l),Cut.tagged (part.read r)⟩
  have off := no_borrow live.graph (inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi])))
  rw [retained,ite_eq_right off]
  exact fun _ m => (Finmap.notMem_empty m).elim

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
