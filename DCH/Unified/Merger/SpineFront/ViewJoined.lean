module
public import DCH.Unified.Merger.SpineFront.IndexedEdit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane


/-- Only slots between two covered neighbors may carry a sentinel. The predicate
`P` records its exact provenance during linking and incident repair. -/
structure ViewIndex (h : Heap) (v : Loc) (u : IncidentRec) (P : Prop) : Prop where
  loc : ∃ row, h.lookup v.addr = some row ∧ row 6 = .ptr u.addr ∧
    (row 7 = optPtr v.shortcut ∨ row 7 = .scalar 1 ∧ P)
  record : h.lookup u.addr = some (incidentRow u)

def ViewLive (h : Heap) (v : Loc) (P : Prop) :=
  (∃ row, h.lookup v.cache = some row ∧ row 6 = .ptr v.addr) ∧ ∃ u, ViewIndex h v u P

def MaskedAt (x : Data) (h : Heap) (v : Loc) := v ∈ x.all ∧ Interior x v.addr ∧ scalarTag h v.addr

def ViewAssets (h : Heap) (xs : List Loc) (allow : Loc → Prop) :=
  ∀ v ∈ xs, (∃ row, h.lookup v.cache = some row ∧ row 6 = .ptr v.addr) ∧
    ∃ u, ViewIndex h v u (allow v) ∧ ∀ w ∈ xs, Avoids u.addr (pins w)

structure ViewRemnant (w h : Heap) (xs : List Loc) (allow : Loc → Prop) : Prop where
  stored : ViewAssets h xs allow
  nodes : ∀ v ∈ xs, v.node ∈ h ∧ h.lookup v.node = w.lookup v.node
  apart : ∀ v ∈ xs, ∀ z ∈ xs, v.node ≠ z.addr

structure ViewJoined (w h k : Heap) (xs ys : List Loc) (a b : Loc) (e : Option Endpoints)
    (allow : Loc → Prop) : Prop where
  old : ViewRemnant w h xs allow
  patch : Assets k ys
  path : Tagged k ys (fun _ _ => none)
  sep : ∀ v ∈ ys, ∀ u ∈ ys, v.node ≠ u.addr
  dis : k.Disjoint h
  left : a ∈ xs
  right : b ∈ xs
  ends : Caps ys e

variable {w h k : Heap} {xs ys : List Loc} {a b v : Loc} {e : Option Endpoints}
  {i : ℕ} {j : PointerBridgeSearch.Links}


variable {allow : Loc → Prop} {P Q : Prop}

theorem ViewAssets.loc (assets : ViewAssets h xs allow) (m : v ∈ xs) : v.addr ∈ h := by
  obtain ⟨_,_,⟨⟨_,rd,_⟩,_⟩,_⟩ := assets _ m
  exact Finmap.mem_of_lookup_eq_some rd

theorem ViewIndex.of (t : IndexedLoc h v u) : ViewIndex h v u P := by
  obtain ⟨⟨_,rd,tag,cut⟩,rec_⟩ := t
  exact ⟨⟨_,rd,tag,.inl cut⟩,rec_⟩

theorem ViewLive.of (t : Live h v) : ViewLive h v P := by
  obtain ⟨c,u,p⟩ := t
  exact ⟨c,u,.of p⟩

theorem ViewLive.imp (t : ViewLive h v P) (im : P → Q) : ViewLive h v Q := by
  obtain ⟨c,u,⟨_,rd,tag,cut⟩,rec_⟩ := t
  exact ⟨c,u,⟨_,rd,tag,cut.imp_right (And.imp id im)⟩,rec_⟩

theorem view_move {g : Heap} (assets : ViewAssets h xs allow) (m : v ∈ xs)
    (read : ∀ i row, h.lookup i = some row → g.lookup i = some row)
    (stable : StableFields g w)
    (same : ∀ i ∈ h, (∀ z ∈ xs, Avoids i (pins z)) → w.lookup i = g.lookup i) :
    ViewLive w v (allow v) := by
  obtain ⟨⟨_,lk,ptr⟩,u,⟨⟨_,rd,key,cut⟩,rec_⟩,off⟩ := assets _ m
  obtain ⟨_,cl,six,_⟩ := stable _ _ (read _ _ lk)
  obtain ⟨_,rl,r,s⟩ := stable _ _ (read _ _ rd)
  exact ⟨⟨_,cl,six.trans ptr⟩,u,⟨_,rl,r.trans key,by rw [s];exact cut⟩,
    (same _ (Finmap.mem_of_lookup_eq_some rec_) off).trans (read _ _ rec_)⟩
namespace ViewJoined
variable (o : ViewJoined w h k xs ys a b e allow)
include o

theorem old_pins (m : v ∈ xs) : (pins v).live h := ⟨o.old.stored.loc m,(o.old.nodes _ m).1⟩
theorem new_pins (m : v ∈ ys) : (pins v).live k := ⟨o.patch.loc m,o.path.mem m⟩

theorem old_away (m : i ∈ h) (mv : v ∈ ys) : Avoids i (pins v) :=
  avoid_live (fun n => o.dis _ n m) (o.new_pins mv)

theorem new_away (m : i ∈ k) (mv : v ∈ xs) : Avoids i (pins v) :=
  avoid_live (o.dis _ m) (o.old_pins mv)

theorem live (m : v ∈ xs ∨ v ∈ ys) : ViewLive (linked (k ∪ h) (pins a) (pins b) e) v (allow v) := by
  rcases m with m|m
  · apply view_move o.old.stored m _ (stable_link (h:=k ∪ h))
    · exact fun i mi off => o.ends.away (off _ o.left) (off _ o.right) (fun _ n => o.old_away mi n)
    exact fun _ _ lk => (Finmap.lookup_union_right
      (fun hit => o.dis _ hit (Finmap.mem_of_lookup_eq_some lk))).trans lk
  apply ViewLive.of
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


variable {l r : List Loc} {p : Loc}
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


end ViewJoined

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
