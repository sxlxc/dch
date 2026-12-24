module
public import DCH.Unified.Merger.SpineFront.FiveSpliced
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open CutList RetireQueue

def kids : Fields 32 := .child 5 leaf.lift RetireQueue.children
def destroy := kids.chain 9

variable {x : Data} {z : SiteData} {o : OwnerRec} {g h base : Heap} {root : ℕ}

theorem order (own : z.owner = some o) :
    z.ids.Perm (z.addr :: o.addr :: bodyIds z) := by
  have tail : (contentKeys z).Perm (bodyIds z) := by
    simp only [contentKeys,bodyIds,boundIds,List.cons_append,List.nil_append,List.append_assoc]
    exact List.Perm.cons _ List.perm_middle.symm
  apply (split_keys z).trans
  simp only [controlKeys,own,Option.map_some,Option.toList_some,List.cons_append,List.nil_append]
  exact (tail.cons _).cons _

structure Ready (z : SiteData) (h : Heap) : Prop where
  size : z.ids.length ≤ 7
  parts : ∃ a, Fragment h a z.ids ∧ destroy.owns (.ptr z.addr) a

theorem Ready.move (ready : Ready z h) (fix : ∀ i ∈ z.ids, g.lookup i = h.lookup i) :
    Ready z g := by
  obtain ⟨n,a,frag,own⟩ := ready
  exact ⟨n,a,⟨frag.mem,fun i r rd => (fix i ((frag.mem i).mp
    (Finmap.mem_of_lookup_eq_some rd))).trans (frag.read _ _ rd)⟩,own⟩

theorem ready (own : z.owner = some o) (cl : ClosedSite x base z)
    (empty : z.inner = []) (nd : z.ids.Nodup)
    (body : ∀ i ∈ contentKeys z, h.lookup i = base.lookup i)
    {row q : Row} (site : h.lookup z.addr = some row) (stop : row 9 = .nil)
    (fields : ∀ i : Fin 10, 2 ≤ i.val → i.val ≤ 5 → row i = siteRow z .nil .nil .nil .nil .nil i)
    (owner : h.lookup o.addr = some q) (last : q 9 = .nil) : Ready z h := by
  have small : z.ids.length ≤ 7 := by
    have opt (v : Option ℕ) : v.toList.length ≤ 1 := by cases v <;> simp
    have sz := storage_size cl
    rw [empty,List.length_nil] at sz
    have := opt (z.lo.line.map Line.addr)
    have := opt (z.hi.line.map Line.addr)
    simp only [SiteData.ids,own,Option.map_some,Option.toList_some,List.length_append,
      List.length_cons,List.length_nil,Finset.length_toList]
    omega
  have uniq := (order own).nodup_iff.mp nd
  obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
  obtain ⟨off,bodyNd⟩ := List.nodup_cons.mp tail
  obtain ⟨a,frag,west,east,eq,sep,lo,b,c,be,bc,hi,d,e,de,dis,tree,nil⟩ :=
    children_fragment cl bodyNd .nil .nil .nil
  have part : Fragment h a (bodyIds z) := by
    refine ⟨frag.mem,fun i r rd => (body i ?_).trans (frag.read _ _ rd)⟩
    have m := (frag.mem i).mp (Finmap.mem_of_lookup_eq_some rd)
    simp only [bodyIds,boundIds,contentKeys,List.mem_append,List.mem_cons,List.not_mem_nil] at m ⊢
    tauto
  have leafPart := (Fragment.nil _).insert owner
  have pair := leafPart.join part
  have sep₁ := leafPart.disjoint part tail
  have header := (Fragment.nil _).insert site
  have swap := List.perm_middle (a:=z.addr) (l₁:=o.addr :: bodyIds z) (l₂:=[])
  rw [List.append_nil] at swap
  have whole := pair.join header
  have child : kids.owns row (DisjointCore.single o.addr q ∪ a) := by
    refine ⟨_,_,rfl,sep₁,?_,west,east,eq,sep,?_,b,c,be,bc,?_,d,e,de,dis,?_,nil⟩
    · rw [fields 5 (by decide) (by decide)]
      change leaf.owns (optPtr (z.owner.map OwnerRec.addr)) _
      rw [own];exact leaf_owns _ last
    · rw [fields 2 (by decide) (by decide)];exact lo
    · rw [fields 3 (by decide) (by decide)];exact hi
    rw [fields 4 (by decide) (by decide)];exact tree
  exact ⟨small,_,⟨fun i => (whole.mem i).trans (swap.trans (order own).symm).mem_iff,whole.read⟩,
    Chain.cons child (stop.symm ▸ Chain.nil) Finmap.notMem_empty
      (pair.disjoint header (swap.nodup_iff.mpr uniq))⟩

end Crossing

end DCH.Unified.Merger.SpineFront
