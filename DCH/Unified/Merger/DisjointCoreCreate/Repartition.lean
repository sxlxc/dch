module
public import DCH.Unified.Merger.DisjointCoreCreate.Reown
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate (HeapSub)
open TieBookWrapper (Split emptySep)
namespace Reown

def order (x : Data) :=
  (x.archive false).flatMap SiteData.ids ++ ((x.archive true).flatMap SiteData.ids ++
    ((x.cuts false).flatMap Cut.ids ++ ((x.cuts true).flatMap Cut.ids ++
    ((x.lane false).map Loc.node ++ ((x.lane true).map Loc.node ++
    (inv (x.lane false) ++ inv (x.lane true)))))))

variable {x : Data} {h : Heap}

theorem ordered (a : Inventory h x.bodyIds) : Inventory h (order x) := by
  refine ⟨?_,?_⟩
  · rw [a.keys]
    simp only [Data.bodyIds,Data.ids,Data.all,Data.both,List.tail_cons,List.map_append,
      List.flatMap_append,order,inv,ids,List.toFinset_append]
    ac_rfl
  rw [a.count]
  simp [Data.bodyIds,Data.ids,Data.all,Data.both,order,inv,ids];omega

def Sites (x : Data) (h : Heap) := ∀ b, ∀ g, HeapSub g h →
  Inventory g ((x.archive b).flatMap SiteData.ids) →
  sites.owns (front ((x.archive b).map SiteData.addr)) g

theorem vacant (nil : ∀ b, x.archive b = []) : Sites x h := by
  intro b g _ a
  rw [nil] at a ⊢
  have e : g = ∅ := by
    apply Finmap.ext_lookup
    intro i
    simp [Finmap.lookup_eq_none,← Finmap.mem_keys,a.keys]
  rw [e];exact Chain.nil

theorem partition (a : Inventory h x.bodyIds) (lane_ : ∀ b, Lane x h b) (site : Sites x h) :
    children.owns (headerRow x) h := by
  obtain ⟨i,_,p,ia,z⟩ := (ordered a).split
  obtain ⟨j,_,q,ja,z⟩ := z.split
  obtain ⟨k,_,r,ka,z⟩ := z.split
  obtain ⟨l,_,s,la,z⟩ := z.split
  obtain ⟨m,_,t,ma,z⟩ := z.split
  obtain ⟨n,_,u,na,z⟩ := z.split
  obtain ⟨o,f,v,oa,fa⟩ := z.split
  have all_ : HeapSub h h := fun _ _ => id
  have left := site false i (split_left all_ p) ia
  have b := split_right all_ p
  have right := site true j (split_left b q) ja
  have c := split_right b q
  have d := split_right c r
  have e := split_right d s
  have g := split_right e t
  have y := split_right g u
  exact ⟨_,_,p.eq,p.sep,left,_,_,q.eq,q.sep,right,
    _,_,r.eq,r.sep,cut (lane_ false) (split_left c r) ka,
    _,_,s.eq,s.sep,cut (lane_ true) (split_left d s) la,
    _,_,t.eq,t.sep,node (lane_ false) (split_left e t) ma,
    _,_,u.eq,u.sep,node (lane_ true) (split_left g u) na,
    _,_,v.eq,v.sep,loc (lane_ false) (split_left y v) oa,
    f,∅,Finmap.union_empty.symm,rows_disjoint_comm (emptySep _),
    loc (lane_ true) (split_right y v) fa,rfl⟩

end Reown
end DCH.Unified.Merger.DisjointCoreCreate
