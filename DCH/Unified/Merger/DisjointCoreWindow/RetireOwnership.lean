module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireFootprint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open CutList SideQueue WindowQueue

/-- A routed header uses field nine as its only owning successor link.
The two archive links and the locator references are borrowed. -/
def children : Fields 32 := .child 2 bounds (.child 3 bounds (.child 4 tree.lift .empty))
def destructor := children.chain 9

def bodyIds (z : SiteData) := boundIds z.lo ++ (boundIds z.hi ++ z.storage.keys.toList)

variable {x : Data} {g h old : Heap} {z : SiteData} {zs : List SiteData}
  {r : ℕ} {s t : Store R_win 10}

theorem reorder (plain : z.owner = none) : z.ids.Perm (z.addr :: bodyIds z) := by
  simp only [SiteData.ids,plain,Option.map_none,Option.toList_none,List.append_nil,
    bodyIds,boundIds,List.cons_append,List.nil_append,List.append_assoc]
  exact List.Perm.cons _ (List.Perm.cons _ List.perm_middle.symm)

theorem children_fragment (cl : ClosedSite x g z) (nd : (bodyIds z).Nodup)
    (p q w : Word) :
    ∃ a, Fragment g a (bodyIds z) ∧ children.owns (siteRow z p q .nil .nil w) a := by
  obtain ⟨l,rest,_⟩ := List.nodup_append.mp nd
  obtain ⟨a,lo,west⟩ := bound_fragment cl.lo l
  obtain ⟨b,hi,east⟩ := bound_fragment cl.hi (List.nodup_append.mp rest).1
  have st : Fragment g z.storage z.storage.keys.toList :=
    ⟨by simp [Finmap.mem_keys],cl.stored⟩
  obtain ⟨c,closed⟩ := cl.tree
  exact ⟨_,lo.join (hi.join st),_,_,rfl,lo.disjoint (hi.join st) nd,west,
    _,_,rfl,hi.disjoint st rest,east,z.storage,∅,Finmap.union_empty.symm,
    rows_disjoint_comm (Finmap.disjoint_empty _),⟨_,c,_,closed⟩,rfl⟩

theorem queue_fragment (rows : Rows g zs) (nd : (zs.flatMap SiteData.ids).Nodup)
    (live : ∀ z ∈ zs, z.owner = none ∧ ClosedSite x g z) :
    ∃ a, Fragment g a (zs.flatMap SiteData.ids) ∧ destructor.owns (front (zs.map SiteData.addr)) a := by
  induction zs with
  | nil => exact ⟨_,Fragment.nil _,Chain.nil⟩
  | cons z zs ih =>
    obtain ⟨⟨p,q,rd,_⟩,tail⟩ := rows
    obtain ⟨plain,cl⟩ := live _ List.mem_cons_self
    have perm := (reorder plain).append_right (zs.flatMap SiteData.ids)
    rw [List.flatMap_cons] at nd ⊢
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
    obtain ⟨b,rest,own⟩ := ih tail (List.nodup_append.mp uniq).2.1
      (fun _ m => live _ (.tail _ m))
    obtain ⟨a,frag,kids⟩ := children_fragment cl (List.nodup_append.mp uniq).1
      p q (front (zs.map SiteData.addr))
    have swap := List.perm_middle (a:=z.addr) (l₁:=bodyIds z) (l₂:=zs.flatMap SiteData.ids)
    have dis := frag.disjoint (rest.insert rd) (swap.nodup_iff.mpr (perm.nodup_iff.mp nd))
    have part := frag.join (rest.insert rd)
    exact ⟨_,⟨fun i => (part.mem i).trans (swap.trans perm.symm).mem_iff,part.read⟩,
      Chain.cons kids own (fun m => fresh (List.mem_append_right _ ((rest.mem _).mp m))) dis⟩

theorem unowned_sublist (ys : List SiteData) :
    ((ys.map unowned).flatMap SiteData.ids).Sublist (ys.flatMap SiteData.ids) := by
  induction ys with
  | nil => exact .slnil
  | cons z ys ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    apply List.Sublist.append _ ih
    simp only [SiteData.ids,unowned,Option.map_none,Option.toList_none,List.append_nil]
    exact (List.sublist_append_left _ _).append_right _

theorem routed_unique (graph : Graph x r old) (route : Routed x s t h g zs) :
    ((side zs false ++ side zs true).flatMap SiteData.ids).Nodup := by
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1
  rw [((side_perm zs).flatMap_right SiteData.ids).nodup_iff,List.flatMap_map]
  change (zs.flatMap SiteData.ids).Nodup
  rw [(route.order.flatMap_right _).nodup_iff]
  exact (nd.sublist (List.filter_sublist.flatMap SiteData.ids)).sublist (unowned_sublist _)

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
