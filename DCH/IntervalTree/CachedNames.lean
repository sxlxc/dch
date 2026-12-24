module

public import DCH.IntervalTree.CachedHome
public import DCH.IntervalTree.ResidentEdit
import Mathlib.Tactic

/-! Uniqueness of the addresses used by physical chunk installation.
A subtree's least endpoint belongs to that subtree. Disjoint siblings
therefore have no equal addresses, even at different internal depths. -/

@[expose] public section
namespace DCH.IntervalTree.BTree.Cached

theorem page_names {α ν : Type*} (p : Page ℝ α) (child : α → Route ν) :
    (p.route child).layout.names = p.entries.flatMap (fun c => (child c).layout.names) := by
  induction p with
  | tip => simp [Page.route,Page.entries]
  | fork k l r il ir => simp [Page.route,Page.entries,Route.layout,Layout.names,il,ir]

private theorem name_comes_from {g min h} (t : Tree h) (v : Valid g min h t) (u) (mem : u ∈ (route h t).layout.names) :
    u.1 ≤ h ∧ u.2 ∈ keys h t := by
  induction h generalizing min with
  | zero =>
    obtain rfl : u = (0,t) := List.mem_singleton.mp mem
    exact ⟨le_rfl,List.mem_singleton_self _⟩
  | succ h ih =>
    rcases List.mem_cons.mp mem with rfl|nested
    · exact ⟨le_rfl,(extrema v).first⟩
    · rw [page_names] at nested
      obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp nested
      have ⟨height,key⟩ := ih _ (v.2 _ hc).2 hm
      exact ⟨height.trans (Nat.le_succ _),List.mem_flatMap.mpr ⟨c,hc,key⟩⟩

theorem route_unique {g min h} (t : Tree h) (v : Valid g min h t) : (route h t).layout.names.Nodup := by
  induction h generalizing min with
  | zero => exact List.nodup_singleton _
  | succ h ih =>
    change ((h+1,t.dir.low) :: ((t.dir.page.route (fun c => route h c.data)).layout.names)).Nodup
    rw [page_names,List.nodup_cons]
    refine ⟨?_,?_⟩
    · intro member
      obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp member
      have bounds := name_comes_from _ (v.2 _ hc).2 _ hm
      exact (Nat.not_succ_le_self _) bounds.1
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun c hc => ih _ (v.2 _ hc).2,?_⟩
      apply v.1.ordered.imp_of_mem
      intro a b ha hb gap u hu v' hv eq
      have ac := v.2 a ha
      have bc := v.2 b hb
      have akey := (name_comes_from _ ac.2 u hu).2
      have bkey := (name_comes_from _ bc.2 v' hv).2
      have lhs := ((good_extrema ac).bound _ akey).2
      have rhs := ((good_extrema bc).bound _ bkey).1
      exact (lhs.trans_lt (gap.trans_le rhs)).ne (congrArg Prod.snd eq)

theorem Root.names_unique {g} (t : Root) (v : t.Valid g) : t.layout.names.Nodup := by
  cases t with
  | empty => exact List.nodup_singleton _
  | live h t => exact route_unique t v

theorem route_depth {g min h} (t : Tree h) (v : Valid g min h t) :
    (route h t).layout.depth ≤ (h+1)*(Nat.clog 2 (2*g)+1) := by
  have agree {ν} (L : Layout ν) : L.depth+1 = (L.materialize (fun _ => ∅)).queryBudget 0 := by
    induction L with
    | stop => rfl
    | slot _ s ih => simp [Layout.depth,Layout.materialize,Index.queryBudget,←ih]; omega
    | cut _ l r il ir => simp [Layout.depth,Layout.materialize,Index.queryBudget,←il,←ir]; omega
  have b := route_budget t v (fun _ => ∅) 0
  rw [←agree] at b; simpa [levelCost] using b

theorem Root.depth_bound {g} (t : Root) (hg : 2 ≤ g) (vt : t.Valid g) :
    t.layout.depth ≤ (Nat.log g t.keys.length+2)*(Nat.clog 2 (2*g)+1) := by
  have h := (t.bounds hg vt).1
  apply le_trans _ (Nat.mul_le_mul_right _ (show t.height+1 ≤ Nat.log g t.keys.length+2 by omega))
  cases t with
  | empty => change 1 ≤ (0+1)*(_+1); omega
  | live h t => exact route_depth _ vt

end DCH.IntervalTree.BTree.Cached
