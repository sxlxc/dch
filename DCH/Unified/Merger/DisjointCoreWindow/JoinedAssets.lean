module
public import DCH.Unified.Merger.DisjointCoreWindow.RemainingRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane

structure Joined (w h k : Heap) (xs ys : List Loc) (a b : Loc) (e : Option Endpoints) : Prop where
  old : Remnant w h xs
  patch : Assets k ys
  path : Tagged k ys (fun _ _ => none)
  sep : ∀ v ∈ ys, ∀ u ∈ ys, v.node ≠ u.addr
  dis : k.Disjoint h
  left : a ∈ xs
  right : b ∈ xs
  ends : Caps ys e

variable {w h k : Heap} {xs ys : List Loc} {a b v : Loc} {e : Option Endpoints}
  {i : ℕ} {j : PointerBridgeSearch.Links}

theorem avoid_live (m : i ∉ h) (live : (pins v).live h) : Avoids i (pins v) :=
  ⟨fun eq => m (eq.symm ▸ live.1),fun eq => m (eq.symm ▸ live.2)⟩

theorem assets_move {g : Heap} (assets : Assets h xs) (m : v ∈ xs)
    (read : ∀ i row, h.lookup i = some row → g.lookup i = some row)
    (stable : StableFields g w)
    (same : ∀ i ∈ h, (∀ z ∈ xs, Avoids i (pins z)) → w.lookup i = g.lookup i) :
    Live w v := by
  obtain ⟨⟨_,lk,ptr⟩,u,⟨⟨_,rd,key,cut⟩,rec_⟩,off⟩ := assets _ m
  exact stable_live stable ⟨_,read _ _ lk,ptr⟩
    (u:=u) ⟨⟨_,read _ _ rd,key,cut⟩,read _ _ rec_⟩
    (same _ (Finmap.mem_of_lookup_eq_some rec_) off)

namespace Joined
variable (o : Joined w h k xs ys a b e)
include o

theorem old_pins (m : v ∈ xs) : (pins v).live h := ⟨o.old.stored.loc m,(o.old.nodes _ m).1⟩
theorem new_pins (m : v ∈ ys) : (pins v).live k := ⟨o.patch.loc m,o.path.mem m⟩

theorem old_away (m : i ∈ h) (mv : v ∈ ys) : Avoids i (pins v) :=
  avoid_live (fun n => o.dis _ n m) (o.new_pins mv)

theorem new_away (m : i ∈ k) (mv : v ∈ xs) : Avoids i (pins v) :=
  avoid_live (o.dis _ m) (o.old_pins mv)

theorem live (m : v ∈ xs ∨ v ∈ ys) : Live (linked (k ∪ h) (pins a) (pins b) e) v := by
  rcases m with m|m
  · apply assets_move o.old.stored m _ (stable_link (h:=k ∪ h))
    · exact fun i mi off => o.ends.away (off _ o.left) (off _ o.right) (fun _ n => o.old_away mi n)
    exact fun _ _ lk => (Finmap.lookup_union_right
      (fun hit => o.dis _ hit (Finmap.mem_of_lookup_eq_some lk))).trans lk
  apply assets_move o.patch m _ (stable_link (h:=k ∪ h))
  · exact fun i mi off => o.ends.away (o.new_away mi o.left) (o.new_away mi o.right) off
  exact fun _ _ lk => TieBookWrapper.leftRead lk

theorem existing : Existing w (linked (k ∪ h) (pins a) (pins b) e) a b ys xs := by
  intro v m l r u q rd
  obtain ⟨mem,eq⟩ := o.old.nodes v m
  have off : v.node ∉ k := fun hit => o.dis _ hit mem
  exact o.ends.existing ((Finmap.lookup_union_right off).trans (eq.trans rd))
    (o.old.apart _ m _ o.left) (o.old.apart _ m _ o.right) (fun _ n => o.old_away mem n)

theorem packet (pre post : List Loc) :
    Segment (linked (k ∪ h) (pins a) (pins b) e) (pre ++ [a]) ys (b::post) := by
  intro l v r eq
  have mv : v ∈ ys := by simp [eq]
  have mem := o.path.mem mv
  obtain ⟨u,q,lu,rq,rd⟩ := read o.path eq
  exact ⟨u,q,lu.extend (List.subset_append_right ..),rq.extend (List.subset_append_left ..),
    o.ends.packet o.path.nd eq (TieBookWrapper.leftRead rd) (o.new_away mem o.left)
      (o.new_away mem o.right) (o.sep v mv)⟩

end Joined
end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
