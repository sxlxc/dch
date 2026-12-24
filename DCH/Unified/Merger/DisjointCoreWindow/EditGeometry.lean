module
public import DCH.Unified.Merger.DisjointCoreWindow.DefinitionAccess
public import DCH.Unified.Merger.DisjointCoreWindow.ResumeHead
public import DCH.Unified.Merger.DisjointCoreWindow.FringeDirection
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

open PacketSite Historical Overlay

variable {data : Data} {zs : List SiteData} {u' : Name} {flip : Bool}

theorem EditSides.history (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t) :
    (∃ name, Logical x I K name) ∧
    ∀ᶠ τ in levels, ∃ view,
      TestCase x b a lo hi τ (painted τ I K) ((painted τ J G).side b).toFinset view ∧
      view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) := by
  cases flip
  · change ReplacementSides _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at out
    exact ⟨out.clipped.logical,out.clipped.splice⟩
  obtain ⟨_,dem⟩ : u' = u ∧ DemotionSides r I J K G b p xs u f x data a lo hi zs v t := out
  obtain ⟨_,_,logic⟩ := dem.original
  exact ⟨⟨_,logic⟩,dem.splice⟩

/-- No edited lane needs a separate heap for a borrowed pivot cache. -/
theorem EditSides.kept_empty (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t) :
    kept flip x a = ∅ := by
  obtain ⟨_,graph⟩ := edit_graph out
  have mp := anchor_lane out.routed.near (by simp : a.pivot ∈ [lo,a.pivot,hi])
  simp [kept,retained,no_borrow graph (inAll mp)]

theorem EditSides.off_lane_definition
    (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t)
    {c : Cut} (chords : Chords x b) (mc : c ∈ x.cuts b)
    (tip : c.left.point = a.pivot.point ∨ c.right.point = a.pivot.point) :
    ∃ k ∈ data.cuts b, (k.left ∉ data.lane b ∨ k.right ∉ data.lane b) ∧
      t.heap.lookup k.left.cache = some (cutPointRow k.left.point) ∧
      t.heap.lookup k.right.cache = some (cutPointRow k.right.point) := by
  obtain ⟨_,graph⟩ := edit_graph out
  obtain ⟨⟨_,logical⟩,hist⟩ := out.history
  obtain ⟨τ,⟨view,test,_⟩,geo,pad⟩ := (hist.and (out.routed.exact.and
    (TieBookWrapper.padded logical.legal K))).exists
  obtain ⟨cut,src,_⟩ := geo b
  obtain ⟨k,mk,off⟩ := test.fixed_family_excludes_lane_endpoints graph pad.legal chords mc tip cut.exactFamily src
  exact ⟨_,mk,off,out.rawDefinitions b k mk⟩

/-- The two worklists cannot both have stationary historical sources
for the same edit, even if one of the worklists is empty. -/
theorem no_two_stationary (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ¬ ∀ d, (painted τ I K).side d = (painted τ J G).side d := by
  filter_upwards [edit_stationary_iff edit] with τ same
  intro both
  have eq := (same b).mp (both b)
  cases b <;> contradiction

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
