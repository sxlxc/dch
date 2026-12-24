module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireOwnership
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SplitterFast Splitter Splitter.ClosedTree CutList


variable {x : Data} {g a : Heap} {z : SiteData} {zs : List SiteData}

theorem storage_size (cl : ClosedSite x g z) :
    z.storage.keys.card ≤ 2*z.inner.length + 1 := by
  obtain ⟨c,rep⟩ := cl.tree
  have len : z.entries.length = z.inner.length := by simp [SiteData.entries,cl.length]
  rw [← len]
  rcases (show closed _ _ _ _ _ from rep) with ⟨_,_,_,empty⟩|⟨_,j,v,b,hdr,bodyRep⟩
  · simp [empty]
  rw [hdr.card]
  cases j
  · obtain ⟨xs,_,_,eq,sh,_⟩ := (show Single v z.entries c z.splitterPhi b from bodyRep)
    rw [← size_eq eq]
    generalize v 0 = root at sh
    cases sh with
    | empty => simp
    | live tree => have := tree.card_le;omega
  exact Nat.add_le_add_right (show JoinedRep v z.entries c z.splitterPhi b from bodyRep).space _

theorem site_size (plain : z.owner = none) (cl : ClosedSite x g z) :
    z.ids.length ≤ 6 + 2*z.inner.length := by
  have opt (o : Option ℕ) : o.toList.length ≤ 1 := by cases o <;> simp
  have := storage_size cl
  have := opt (z.lo.line.map Line.addr)
  have := opt (z.hi.line.map Line.addr)
  simp only [SiteData.ids,plain,Option.map_none,Option.toList_none,List.length_append,
    List.length_cons,List.length_nil,Finset.length_toList]
  omega

theorem walk_pays : destructor.rate * 2 ≤ I_walk := by
  have fee : destructor.rate = fastSplitter.C + 65 := by
    simp only [destructor,children,Fields.chain,Fields.child,Fields.empty,bounds,leaf,
      Destructor.lift,tree]
    omega
  have rate : 3 ≤ rate_sp := by have := oracle_room;have := oracle_rate;omega
  have large : 1000 ≤ fastSplitter.C := cap_min
  have := Nat.mul_le_mul_right fastSplitter.C rate
  rw [fee]
  have := walk_room
  omega

theorem footprint_cost (live : ∀ z ∈ zs, z.owner = none ∧ ClosedSite x g z) :
    destructor.rate * (zs.flatMap SiteData.ids).length ≤
      destructor.rate * (6 * zs.length) + archiveReserve zs := by
  induction zs with
  | nil => simp [archiveReserve]
  | cons z zs ih =>
    obtain ⟨plain,cl⟩ := live _ List.mem_cons_self
    have bound := Nat.mul_le_mul_left destructor.rate (site_size plain cl)
    rw [Nat.mul_add,← Nat.mul_assoc] at bound
    have := Nat.mul_le_mul_right z.inner.length walk_pays
    specialize ih (fun _ m => live _ (.tail _ m))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one,
      archiveReserve,List.map_cons,List.sum_cons,siteReserve] at ih ⊢
    omega

def fixedCost := destructor.rate * (1 + 6*32)

theorem queue_cost (live : ∀ z ∈ zs, z.owner = none ∧ ClosedSite x g z)
    (small : zs.length ≤ 32) (frag : Fragment g a (zs.flatMap SiteData.ids)) :
    destructor.rate * (1+a.keys.card) ≤ fixedCost + archiveReserve zs := by
  have keys : a.keys = (zs.flatMap SiteData.ids).toFinset := by
    ext i;rw [Finmap.mem_keys,frag.mem,List.mem_toFinset]
  have cost := footprint_cost live
  have bound := Nat.mul_le_mul_left destructor.rate (Nat.mul_le_mul_left 6 small)
  rw [keys,Nat.mul_add,Nat.mul_one,fixedCost,Nat.mul_add,Nat.mul_one]
  have := Nat.mul_le_mul_left destructor.rate (List.toFinset_card_le (zs.flatMap SiteData.ids))
  omega

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
