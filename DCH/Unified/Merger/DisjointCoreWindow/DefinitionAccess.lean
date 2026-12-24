module
public import DCH.Unified.Merger.DisjointCoreWindow.DefinitionRead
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
variable {data : Data} {zs : List SiteData} {u' : Name} {flip : Bool}

def Readable (flip : Bool) (_a : Anchors) (h : Heap) (q : Loc) :=
  ∀ s : ArchivePath.State, s.heap = h → s.reg 0 = .ptr q.cache →
    ((readDefinition flip).toRoutine 8).Runs s (readResult s q) 5 s.size

theorem EditSides.rawDefinitions (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t)
    (d : Bool) (c : Cut) (mc : c ∈ data.cuts d) :
    t.heap.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    t.heap.lookup c.right.cache = some (cutPointRow c.right.point) := by
  cases flip
  · change ReplacementSides _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at out
    obtain ⟨_,_,_,_,part,_,_,_,lanes,_⟩ := out.result
    obtain ⟨l,r⟩ := (lanes.cuts d).points _ mc
    exact ⟨part.read l,part.read r⟩
  obtain ⟨_,dem⟩ : u' = u ∧ DemotionSides r I J K G b p xs u f x data a lo hi zs v t := out
  obtain ⟨_,_,_,part,_,_,lanes,_⟩ := dem.result
  obtain ⟨l,r⟩ := (lanes.cuts d).points _ mc
  exact ⟨part.read l,part.read r⟩

theorem EditSides.definitions (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t)
    (_edit : PerturbedEdit I K b p xs J G flip) :
    (∀ d, ∀ c ∈ data.cuts d, Readable flip a t.heap c.left ∧ Readable flip a t.heap c.right) ∧
      (∀ i ∈ kept flip x a, ∃ c ∈ data.cuts b, i = c.left.cache ∨ i = c.right.cache) := by
  constructor
  · intro d c mc
    obtain ⟨l,r⟩ := out.rawDefinitions d c mc
    have access (q : Loc) (rd : t.heap.lookup q.cache = some (cutPointRow q.point)) :
        Readable flip a t.heap q := by
      intro s hp cur
      exact readPoint flip cur (Cut.tagged (hp.symm ▸ rd))
    exact ⟨access _ l,access _ r⟩
  cases flip
  · change ReplacementSides _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at out
    obtain ⟨_,_,_,_,_,_,_,_,lanes,_⟩ := out.result
    intro i m
    obtain ⟨c,mc,eq⟩ := lanes.definitions.accounted i m
    rw [lanes.cuts_eq]
    exact ⟨_,List.mem_map_of_mem mc,eq⟩
  exact fun _ m => (Finmap.notMem_empty m).elim

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
