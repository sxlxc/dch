module
public import DCH.Unified.Merger.DisjointCoreWindow.OwnerLoop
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

open TaggedLane SymbolicApply

def payload (vs : List Loc) : MarkList := vs.map fun v => (v.node,v.point)

variable {h g : Heap} {vs : List Loc} {j : PointerBridgeSearch.Links}
  {l m r : Choice}

theorem payload_nodes (vs : List Loc) : (payload vs).map Prod.fst = vs.map Loc.node := by
  rw [payload,List.map_map];rfl

theorem payload_start (vs : List Loc) : patchNextWord (payload vs) = after vs := by
  cases vs <;> rfl

theorem payload_rows (tag : Tagged h vs j) :
    PatchListRows h (patchNextWord (payload vs)) (payload vs) := by
  induction vs generalizing h j with
  | nil => trivial
  | cons v vs _ =>
    have nd := tag.nd
    rw [← payload_nodes] at nd
    apply mark_rows nd
    intro l i p r e
    obtain ⟨as,bs,eq,a,b⟩ := List.map_eq_append_iff.mp e
    obtain ⟨z,tail,rfl,head,c⟩ := List.map_eq_cons_iff.mp b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
    obtain ⟨_,_,_,_,lk⟩ := read tag eq
    refine ⟨_,lk,rfl,rfl,rfl,?_⟩
    rw [← c]
    exact (payload_start tail).symm

theorem pair_apart (nd : (vs.flatMap pair).Nodup) :
    List.Disjoint (vs.map Loc.node) (vs.map Loc.addr) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨one,tail,sep⟩ := List.nodup_append.mp nd
    have ne : v.node ≠ v.addr := by simpa [pair] using one
    intro i a b
    rw [List.map_cons,List.mem_cons] at a b
    rcases a with rfl|n
    · rcases b with eq|k
      · contradiction
      obtain ⟨u,mu,e⟩ := List.mem_map.mp k
      exact sep _ (by simp [pair]) u.addr (List.mem_flatMap.mpr ⟨u,mu,by simp [pair]⟩) e.symm
    rcases b with rfl|k
    · obtain ⟨u,mu,e⟩ := List.mem_map.mp n
      exact sep _ (by simp [pair]) u.node (List.mem_flatMap.mpr ⟨u,mu,by simp [pair]⟩) e.symm
    exact ih tail n k

theorem Marked.pending (out : Marked l m r h g (payload vs)) (path : Tagged h vs j)
    (nd : (vs.flatMap pair).Nodup) (live : ∀ w ∈ vs, w.addr ∈ h) :
    Pending h g (ownerWord l m r) [] vs := by
  intro pre w post eq
  have mw : w ∈ vs := by simp [eq]
  have mem : (w.node,w.point) ∈ payload vs := List.mem_map_of_mem mw
  obtain ⟨_,_,_,_,rd⟩ := read path eq
  obtain ⟨loc,lk⟩ := Finmap.mem_iff.mp (live _ mw)
  obtain ⟨row,before_,after_⟩ := out.rows _ mem
  cases Option.some.inj (before_.symm.trans rd)
  refine ⟨_,loc,rd,rfl,rfl,rfl,lk,after_,(out.away _ ?_).trans lk⟩
  rw [payload_nodes]
  exact fun hit => pair_apart nd hit (List.mem_map_of_mem mw)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
