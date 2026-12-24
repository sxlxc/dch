module
public import DCH.Unified.Merger.DisjointCoreFront.Search
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TaggedBridgeSearch PointerBridgeSearch
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Split sepKeys)

def nodes (x : Data) (b : Bool) := (x.lane b).map Loc.node
def addr (x : Data) (b : Bool) := atAddr (nodes x b)
def tags (x : Data) (b : Bool) (i : ℕ) := Word.ptr (atAddr ((x.lane b).map Loc.addr) i)
def path (x : Data) (b : Bool) := model ((x.lane b).map Loc.point)
def rewire (x : Data) (b : Bool) (j : Links) : Data := {x with jump := Function.update x.jump b j}

variable {x : Data} {b : Bool} {i r : ℕ} {h z : Heap}

theorem path_length : (path x b).length = (nodes x b).length := by
  simp [path,model,nodes]

theorem node_mem (hi : i < (path x b).length) : addr x b i ∈ nodes x b := by
  rw [path_length] at hi
  simp [addr,atAddr,hi]

structure Preserved (x : Data) (b : Bool) (r : ℕ) (h z : Heap) : Prop where
  root : z.lookup r = h.lookup r
  loc : ∀ v ∈ x.all, z.lookup v.addr = h.lookup v.addr ∧ z.lookup v.cache = h.lookup v.cache
  cut : ∀ d, ∀ c ∈ x.cuts d, ∀ i ∈ c.ids, z.lookup i = h.lookup i
  sites : ∀ s ∈ x.both, ∀ i ∈ s.ids, z.lookup i = h.lookup i
  other : ∀ d, d ≠ b → ∀ i ∈ nodes x d, z.lookup i = h.lookup i

theorem preserved (g : Graph x r h)
    (same : ∀ i ∉ nodes x b, z.lookup i = h.lookup i) : Preserved x b r h z := by
  have nd := g.unique
  unfold Data.ids at nd
  obtain ⟨root,rest⟩ := List.nodup_cons.mp nd
  obtain ⟨one,_,sites⟩ := List.nodup_append.mp rest
  obtain ⟨two,_,cuts⟩ := List.nodup_append.mp one
  obtain ⟨_,ndNode,loc⟩ := List.nodup_append.mp two
  have sub {j} (m : j ∈ nodes x b) : j ∈ x.all.map Loc.node := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (inAll mv)
  refine ⟨same _ (fun m => root (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (sub m))))),
    fun v m => ⟨same _ (fun n => loc _ (List.mem_append_left _ (List.mem_map_of_mem m))
      _ (sub n) rfl),same _ (fun n => loc _ (List.mem_append_right _ (List.mem_map_of_mem m))
      _ (sub n) rfl)⟩,?_,?_,?_⟩
  · intro d c mc i mi
    have cm : c ∈ x.cuts false ++ x.cuts true := by
      cases d
      · exact List.mem_append_left _ mc
      exact List.mem_append_right _ mc
    exact same _ (fun n => cuts _ (List.mem_append_right _ (sub n)) _
      (List.mem_flatMap.mpr ⟨_,cm,mi⟩) rfl)
  · intro s ms j mj
    exact same _ (fun n => sites _ (List.mem_append_left _ (List.mem_append_right _ (sub n)))
      _ (List.mem_flatMap.mpr ⟨s,ms,mj⟩) rfl)
  intro d ne j mj
  rw [Data.all,List.map_append] at ndNode
  have apart := (List.nodup_append.mp ndNode).2.2
  apply same
  intro hit
  cases d <;> cases b
  · exact ne rfl
  · exact apart _ mj _ hit rfl
  · exact apart _ hit _ mj rfl
  exact ne rfl

theorem both_mem {d : Bool} {s : SiteData} (m : s ∈ x.archive d) : s ∈ x.both := by
  cases d
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem Preserved.resident (a : Preserved x b r h z) (j : Links) {d : Bool}
    (old : Resident x h d) : Resident (rewire x b j) z d := by
  refine ⟨?_,old.keyOrder,?_⟩
  · intro i hi
    let s := (x.archive d)[i]'hi
    have keep := a.sites s (both_mem (List.getElem_mem hi))
    obtain ⟨rd,⟨lo,ll,ls⟩,⟨up,ul,us⟩,cl,os⟩ := old.rows i hi
    have line (l : Line) (m : l ∈ s.lo.line ∨ l ∈ s.hi.line) : l.addr ∈ s.ids := by
      rcases m with m|m
      · simp [SiteData.ids,show s.lo.line = some l from m]
      simp [SiteData.ids,show s.hi.line = some l from m]
    refine ⟨(keep s.addr (by simp [SiteData.ids])).trans rd,
      ⟨lo,(keep s.lo.addr (by simp [SiteData.ids])).trans ll,?_⟩,
      ⟨up,(keep s.hi.addr (by simp [SiteData.ids])).trans ul,?_⟩,cl,?_⟩
    · intro l m
      obtain ⟨u,v,e,rest⟩ := ls l m
      exact ⟨u,v,(keep _ (line l (.inl m))).trans e,rest⟩
    · intro l m
      obtain ⟨u,v,e,rest⟩ := us l m
      exact ⟨u,v,(keep _ (line l (.inr m))).trans e,rest⟩
    intro o m
    have om : s.owner = some o := m
    exact ⟨(keep o.addr (by simp [SiteData.ids,om])).trans (os o m).1,(os o m).2⟩
  intro s m
  obtain ⟨sub,len,tree,read,last⟩ := old.trees s m
  refine ⟨sub,len,tree,?_,last⟩
  intro i row lk
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  exact (a.sites s (both_mem m) i (List.mem_append_right _ (Finset.mem_toList.mpr mem))).trans
    (read _ _ lk)

end DCH.Unified.Merger.DisjointCoreFront
