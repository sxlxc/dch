module
public import DCH.Unified.Merger.DisjointCoreWindow.ReplacementClip
public import DCH.Unified.Merger.DisjointCoreWindow.SideExterior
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
open SideQueue
variable {zs : List SiteData} {data : Data} {old : Heap}

theorem marked_rewired
    (log : Rewired core g zs) (perm : zs.Perm (queueSites x s)) (graph : Graph x r old)
    (part : Split s.heap core f) (final : Split t.heap g f)
    (prior : MarkedLanes x data r b a I J K G gone s core) :
    MarkedLanes x data r b a I J K G gone {s with heap := t.heap} g := by
  have idx := log.indices perm graph prior.indices part final
  refine ⟨idx,⟨?_,prior.definitions.accounted⟩,prior.cuts_eq,
    fun d => by rw [prior.cuts_eq];exact idx.decks d,prior.archives,prior.oriented,?_,prior.exact⟩
  · intro d c mc
    obtain ⟨l,r⟩ := (idx.decks d).points (scrubCut s c) (List.mem_map_of_mem mc)
    exact ⟨Cut.tagged (final.read l),Cut.tagged (final.read r)⟩
  intro d
  obtain ⟨pts,⟨j,path⟩,live⟩ := prior.protectedPaths d
  refine ⟨pts,⟨j,path.toLayout,fun i lt => log.preserve part final
    (path.nodeRow i lt) (.inl (by simp [TaggedBridgeSearch.taggedRow]))⟩,?_⟩
  intro q m
  obtain ⟨⟨⟨c,cache,ptr⟩,record,⟨w,loc,inc,cut⟩,lk⟩,safe⟩ := live _ m
  have kept := log.preserve part final loc (.inr (by simp [inc]))
  refine ⟨?_,safe.move loc kept⟩
  refine ⟨⟨c,log.preserve part final cache (.inr (by simp [ptr])),ptr⟩,record,
    ⟨w,kept,inc,cut⟩,log.preserve part final lk (.inr ?_)⟩
  intro a
  change optPtr (record.hitSites 0) ≠ .scalar a
  cases record.hitSites 0 <;> simp [optPtr]

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
