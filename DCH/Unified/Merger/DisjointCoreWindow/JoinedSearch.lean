module
public import DCH.Unified.Merger.DisjointCoreWindow.JoinedAssets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane
namespace Joined

variable {w h k : Heap} {xs ys : List Loc} {a b v : Loc} {e : Option Endpoints}
  {i : ℕ} {j : PointerBridgeSearch.Links}
variable {l r : List Loc} {p : Loc} (o : Joined w h k xs ys a b e)
include o

theorem nodup (nd : ((l ++ p::r).map Loc.node).Nodup) (sub : l ++ r ⊆ xs) :
    ((l ++ ys ++ r).map Loc.node).Nodup := by
  have away (i) (mi : i ∈ xs.map Loc.node) (j) (mj : j ∈ ys.map Loc.node) : i ≠ j := by
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mi
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mj
    exact (o.old_away (o.old.nodes u mu).1 mv).2
  have left : l.map Loc.node ⊆ xs.map Loc.node :=
    List.map_subset _ (List.Subset.trans (List.subset_append_left ..) sub)
  have right : r.map Loc.node ⊆ xs.map Loc.node :=
    List.map_subset _ (List.Subset.trans (List.subset_append_right ..) sub)
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at nd ⊢
  refine ⟨⟨nd.1,o.path.nd,fun i m => away i (left m)⟩,nd.2.1.2,?_⟩
  intro i mi j mj
  rcases List.mem_append.mp mi with m|m
  · exact nd.2.2 i m j (.tail _ mj)
  exact (away j (right mj) i m).symm

theorem changed (chain : Tagged w ((l ++ [a]) ++ p :: b :: r) j)
    (free : FreeOf w ((l ++ [a]) ++ p :: b :: r) p)
    (sub : (l ++ [a]) ++ b :: r ⊆ xs) :
    ∃ jump, Tagged (linked (k ∪ h) (pins a) (pins b) e)
      ((l ++ [a]) ++ ys ++ b :: r) jump :=
  replace chain free (fun v m => o.existing v (sub m)) (o.packet l r) (o.nodup chain.nd sub)

theorem unchanged (chain : Tagged w l j) (sub : l ⊆ xs)
    (off : ∀ v ∈ l, v.node ≠ a.node ∧ v.node ≠ b.node) :
    Tagged (linked (k ∪ h) (pins a) (pins b) e) l j := by
  apply chain.move
  intro v m
  obtain ⟨u,z,eq⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,rd⟩ := read chain eq
  have new := o.existing _ (sub m) _ _ _ _ rd
  rw [ite_eq_right (off v m).1,ite_eq_right (off v m).2] at new
  exact new.trans rd.symm

end Joined

open DCH.JoinDelete.Physical (Directory)
open InitLane (Wide)

theorem joining {D : Directory} {b : Bool} {xs : List Point} {a c : Loc}
    {h w f : Heap} {s t : Wide} {vs : List Loc} (old : Remnant w h vs)
    (att : Attached D b xs a c h f s t) (left : a ∈ vs) (right : c ∈ vs) :
    ∃ k ys e, Joined w h k vs ys a c e ∧ ys.map Loc.point = packet false b xs ∧
      Split t.heap (linked (k ∪ h) (pins a) (pins c) e) f := by
  obtain ⟨_,locs,ads,_,k,e,rows,pts,access,bk,order,part,_,ends,sp⟩ := att.layout
  obtain ⟨la,na,pa⟩ := packed_maps access.len
  rw [← na,← la] at ends
  exact ⟨k,packed locs ads,e,⟨old,packet_assets rows access bk order part,
    packet_tagged access bk order part,fun _ m _ n => packet_separate access m n,
    (rows_disjoint_union_right.mp part.sep).1,left,right,caps ends⟩,pa.trans pts,sp⟩

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
