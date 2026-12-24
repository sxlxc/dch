module
public import DCH.Unified.Merger.DisjointCoreWindow.ReopenSingle
public import DCH.Unified.Merger.DisjointCoreWindow.OpenHead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

open CutList SideQueue
variable {z : SiteData} {h f g old : Heap} {x : Data} {r : ℕ} {zs : List SiteData}
  {v t : Store R_win 10} {b : Bool}

private def withoutRows (h : Heap) : List ℕ → Heap
  | [] => h
  | i::is => (withoutRows h is).erase i

private theorem outside (h : Heap) (ks : List ℕ) (i : ℕ) :
    (withoutRows h ks).lookup i = if i ∈ ks then none else h.lookup i := by
  induction ks with
  | nil => simp [withoutRows]
  | cons j ks ih =>
    by_cases e : i = j
    · subst j;simp [withoutRows]
    simp [withoutRows,Finmap.lookup_erase_ne e,e,ih]

theorem storage_split (cl : ClosedSite x g z) :
    ∃ h, Split g z.storage h := by
  refine ⟨withoutRows g z.storage.keys.toList,?_,?_⟩
  · apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ z.storage
    · obtain ⟨row,rd⟩ := Finmap.mem_iff.mp m
      rw [Finmap.lookup_union_left m,rd,cl.stored i row rd]
    rw [Finmap.lookup_union_right m,outside,ite_eq_right (by simpa [Finmap.mem_keys] using m)]
  intro i m
  apply Finmap.lookup_eq_none.mp
  rw [outside,ite_eq_left (by simpa [Finmap.mem_keys] using m)]

theorem routed_off (graph : Graph x r old) (route : Routed x v t h g zs)
    (m : z ∈ side zs b) : ∀ i ∈ keys z, i ∉ z.storage := by
  obtain ⟨y,my,_,rfl⟩ := mem_side.mp m
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp (route.order.subset my)
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1
  have solo : d.ids.Nodup := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem (List.mem_filter.mp md).1
    rw [eq,List.flatMap_append,List.flatMap_cons] at nd
    exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have apart := (List.nodup_append.mp solo).2.2
  change ∀ i ∈ keys d, i ∉ d.storage
  intro i hit live
  exact apart _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hit)))
    _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr live)) rfl

theorem resume_input {tail : List SiteData} {s : ArchivePath.State} {lane : List Loc}
    (graph : Graph x r old) (route : Routed x v t h g zs)
    (sp : Split s.heap g f) (first : side zs b = z :: tail) (cl : ClosedSite x g z)
    (cur : s.reg 32 = .ptr z.addr)
    (slice : Cursor.Slice lane (s.reg 33) (s.reg 34) (s.reg 35) (s.reg 36)) :
    ∃ a, ResumeInput s z a f (front (tail.map SiteData.addr)) lane := by
  obtain ⟨a,part⟩ := storage_split cl
  have rows := route.log.newRows b
  rw [first] at rows
  obtain ⟨⟨p,q,site,west,east⟩,_⟩ := rows
  have rd : At g z p q (front (tail.map SiteData.addr)) .nil .nil .nil .nil :=
    ⟨site,west,east⟩
  have sep := sp.sep
  rw [part.eq,Finmap.disjoint_union_left] at sep
  have nd := route.unique
  rw [List.flatMap_append] at nd
  have one : ((side zs b).flatMap keys).Nodup := by
    cases b
    · exact (List.nodup_append.mp nd).1
    exact (List.nodup_append.mp nd).2.1
  rw [first,List.flatMap_cons] at one
  refine ⟨a,⟨⟨by rw [sp.eq,part.eq,Finmap.union_assoc],
    (Finmap.disjoint_union_right ..).mpr ⟨part.sep,sep.1⟩⟩,sep.2,⟨p,q,rd.move ?_⟩,
      (List.nodup_append.mp one).1,cur,slice⟩⟩
  intro i m
  have off := routed_off graph route (b:=b) (z:=z) (by simp [first]) i m
  rw [part.eq,Finmap.lookup_union_right off]

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
