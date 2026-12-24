module
public import DCH.Unified.Merger.DisjointCoreWindow.WingRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

variable {x : Data} {r : ℕ} {h : Heap} {d : Bool} {J : Inputs} {t : Params}
  {c : Cut} {v : Loc} {east : Bool} {k : Shortcut}

theorem tip_adjacent (graph : Graph x r h) (dir : Direction t J x d) (legal : J.Legal) (chords : Chords x d)
    (mc : c ∈ x.cuts d) (east : Bool) (mv : v ∈ x.lane d) (eq : v.point = (tip east c).point) :
    ∃ w ∈ adjacentLoc x east v, c ∈ linkedCut x w := by
  obtain ⟨a,ml,l⟩ := List.mem_map.mp (chord_points chords mc).1
  obtain ⟨b,mr,r⟩ := List.mem_map.mp (chord_points chords mc).2
  have ordered : (a.eval t).1 < (b.eval t).1 := by
    simp only [Loc.eval,l,r];exact dir.valid _ mc
  have chain := (dir.source.trans (legal.side_canonical d)).symm
  have nd := lane_nodup graph d
  cases east
  · have e : v = b := List.inj_on_of_nodup_map (show ((x.lane d).map (Loc.eval t)).Nodup by
      rw [← chain];exact (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e)))
      mv mr (by simp only [Loc.eval,r,eq];rfl)
    subst v
    obtain ⟨l,u,span⟩ := List.append_of_mem mr
    have fresh := fun m => (List.nodup_append.mp (span ▸ nd)).2.2 b m b List.mem_cons_self rfl
    rw [span,List.map_append,List.map_cons] at chain
    have adj := Publish.previous_of_cut chain
    rw [List.getLast?_map] at adj
    change ∃ w ∈ adjacentLoc x false b, _
    have prev : adjacentLoc x false b = l.getLast? := by
      dsimp only [adjacentLoc]
      rw [lane_side graph mr,span,List.idxOf_append_of_notMem fresh,List.idxOf_cons_self,
        Nat.add_zero]
      simp
    rw [prev]
    cases e : l.getLast? with
    | none =>
      rw [e] at adj
      exact (ordered.not_ge (adj _ (vertex_of_lane dir.bare legal ml))).elim
    | some w =>
      rw [e] at adj
      have mw : w ∈ x.lane d := by rw [span];exact List.mem_append_left _ (List.mem_of_getLast? e)
      exact ⟨w,rfl,prev_linked graph dir legal chords mc mw (by rw [show c.right.eval t = b.eval t by simp only [Loc.eval,r]];exact adj)⟩
  have e : v = a := List.inj_on_of_nodup_map (show ((x.lane d).map (Loc.eval t)).Nodup by
    rw [← chain];exact (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e)))
    mv ml (by simp only [Loc.eval,l,eq];rfl)
  subst v
  obtain ⟨xs,u,span⟩ := List.append_of_mem ml
  have fresh := fun m => (List.nodup_append.mp (span ▸ nd)).2.2 a m a List.mem_cons_self rfl
  change ∃ w ∈ adjacentLoc x true a, _
  have nxt : adjacentLoc x true a = u.head? := by
    dsimp only [adjacentLoc]
    rw [lane_side graph ml,span,List.idxOf_append_of_notMem fresh,List.idxOf_cons_self]
    simp [List.getElem?_append_right,List.head?_eq_getElem?]
  rw [nxt]
  rw [span,List.map_append,List.map_cons] at chain
  cases u with
  | nil =>
    have inc := upperChain_increasing (J.side d).toFinset
    rw [chain] at inc
    have earlier : b ∈ xs := by
      rw [span] at mr
      exact (List.mem_append.mp mr).resolve_right fun q =>
        ordered.ne (congrArg (fun z => (Loc.eval t z).1) (List.mem_singleton.mp q).symm)
    exact (ordered.asymm ((List.pairwise_append.mp inc).2.2 _ (List.mem_map_of_mem earlier)
      _ List.mem_cons_self)).elim
  | cons w u =>
    have mw : w ∈ x.lane d := by simp [span]
    have eq : UpperChain (J.side d).toFinset = (xs.map (Loc.eval t) ++ [a.eval t]) ++
        w.eval t :: u.map (Loc.eval t) := by simp [chain]
    have adj := Publish.previous_of_cut eq
    rw [List.getLast?_concat] at adj
    exact ⟨w,rfl,next_linked graph dir legal chords mc mw (by rw [show c.left.eval t = a.eval t by simp only [Loc.eval,l]];exact adj)⟩

theorem tip_unlinked (graph : Graph x r h) (dir : Direction t J x d) (legal : J.Legal) (chords : Chords x d)
    (mc : c ∈ x.cuts d) (east : Bool) (mv : v ∈ x.lane d)
    (eq : v.point = (tip east c).point) : linkedCut x v = none := by
  obtain ⟨k,ev,mk⟩ := cut_eval dir mc
  obtain ⟨a,b,l,r⟩ := cut_vertices graph dir legal chords mc ev
  have eval : v.eval t = (tip east c).eval t := by simp only [Loc.eval,eq]
  cases e : linkedCut x v with
  | none => rfl
  | some q =>
    have mq := linked_mem graph mv (c:=q) e
    obtain ⟨j,ej,mj⟩ := cut_eval dir mq
    obtain ⟨_,_,u,w⟩ := cut_vertices graph dir legal chords mq ej
    have inside := (strict_iff_inside u w (vertex_of_lane dir.bare legal mv)).mp
      ((linked_strict graph dir mv mq ej).mp e)
    have atTip : (v.eval t).1 ∈ k.extent (upperClosure (J.side d).toFinset) := by
      rw [k.extent_of_vertices l r]
      have le := k.ordered.le
      rw [a,b] at le ⊢
      rw [eval]
      cases east
      · exact ⟨le,le_rfl⟩
      exact ⟨le_rfl,le⟩
    have same : k = j := by
      by_contra ne
      exact Set.disjoint_left.mp (dir.apart mk mj ne) atTip
        (by dsimp only;rw [j.extent_of_vertices u w];exact ⟨inside.1.le,inside.2.le⟩)
    rw [← same,a,b,eval] at inside
    cases east
    · exact (lt_irrefl _ inside.2).elim
    exact (lt_irrefl _ inside.1).elim

theorem wing_tip (graph : Graph x r h) (dir : Direction t J x d) (legal : J.Legal) (chords : Chords x d)
    (mc : c ∈ x.cuts d) (east : Bool) (mv : v ∈ x.lane d)
    (eq : v.point = (tip east c).point) : c ∈ wingCut x east v := by
  obtain ⟨w,mw,hit⟩ := tip_adjacent graph dir legal chords mc east mv eq
  rw [wingCut,tip_unlinked graph dir legal chords mc east mv eq]
  exact Option.filter_eq_some_iff.mpr ⟨Option.bind_eq_some_iff.mpr ⟨w,mw,hit⟩,by simp [eq]⟩

end DCH.Unified.Merger.DisjointCoreWindow
