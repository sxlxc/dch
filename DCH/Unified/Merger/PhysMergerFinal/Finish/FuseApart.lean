module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRestrict
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCutBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

namespace Restrict
variable {f q zone : Heap} {p s : Option ℕ} {word : Word}
  {left right : List Cut} {extraHeap : Heap} {D : ℕ → Prop}

def Apart (x : Data) (root : ℕ) (f : Heap) := ∀ i ∈ x.ids root, i ∉ f

def Clear (root : ℕ) (cs : List Cut) (f : Heap) :=
  ∀ i ∈ root :: cs.flatMap Cut.ids, i ∉ f

theorem Apart.clear (off : Apart x root f) (d) : Clear root (x.cuts d) f := by
  intro i m
  apply off
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  obtain ⟨_,mc,mi⟩ := List.mem_flatMap.mp m
  exact cut_id (List.mem_flatMap.mpr ⟨_,mem_pool mc,mi⟩)

theorem Clear.sub (off : Clear root cs f) (sub : left ⊆ cs) : Clear root left f := by
  intro i m
  apply off
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  obtain ⟨_,mc,mi⟩ := List.mem_flatMap.mp m
  exact .tail _ (List.mem_flatMap.mpr ⟨_,sub mc,mi⟩)

theorem links (off : Clear root cs f) (a : Links h root d cs) :
    Links (part f h) root d cs :=
  a.transfer fun i mi => read (off i (((Cut.addr_sub _).cons_cons _).subset mi))

theorem stable (off : Clear root cs f) (a : Stable k h root d cs) :
    Stable (part f k) (part f h) root d cs := by
  have keep := a.transfer (g:=part f h) fun i mi => read (off i mi)
  refine ⟨keep.toLinks,?_⟩
  intro c mc u v pin
  apply keep.pins _ mc
  have before (i) (mi : i ∈ c.ids) : (part f k).lookup i = k.lookup i :=
    read (off i (.tail _ (List.mem_flatMap.mpr ⟨_,mc,mi⟩)))
  unfold SpineFront.PinnedRow SpineFront.Definitions at pin
  rw [before c.left.cache (by simp [Cut.ids]),before c.right.cache (by simp [Cut.ids]),
    before c.addr List.mem_cons_self] at pin
  exact pin

theorem state (off : Apart x root f) (st : Chord.State x root h) :
    Chord.State x root (part f h) := by
  refine ⟨st.unique,?_,?_,?_,st.order,?_,st.marks⟩
  · intro i mi
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (st.live _ mi)
    exact Finmap.mem_of_lookup_eq_some ((read (off _ mi)).trans rd)
  · intro b;rw [read (off root List.mem_cons_self)];exact st.heads b
  · intro b
    refine ⟨(st.lanes b).unique,?_⟩
    intro i hi
    have m := mem_all (List.getElem_mem hi)
    dsimp only
    rw [read (off _ (.tail _ (locBody (addrLoc m)))),read (off _ (.tail _ (locBody (cacheLoc m))))]
    exact (st.lanes b).cells i hi
  intro b c mc
  obtain ⟨u,v,br,pin⟩ := st.guards _ _ mc
  refine ⟨_,_,br,?_⟩
  have before (i) (mi : i ∈ c.ids) : (part f h).lookup i = h.lookup i :=
    read (off _ (.tail _ (cut_body mc mi)))
  unfold SpineFront.PinnedRow SpineFront.Definitions
  rw [before c.left.cache (by simp [Cut.ids]),before c.right.cache (by simp [Cut.ids]),
    before c.addr List.mem_cons_self]
  exact pin

end Restrict
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
