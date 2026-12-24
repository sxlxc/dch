module
public import DCH.Unified.Merger.TwoPhaseEngine.WingPath
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedAccess
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap)
open PerturbCmp Overlay SpineCore DisjointCoreCreate.Bridge
open scoped Classical

variable {r : ℕ} {x y : Data} {d : Bool} {A : Inputs} {τ : Params} {h base g old : Heap}
  {tab : IncidentTable}
local notation "T" => List.toFinset (Inputs.side A d)
local notation "H" => Data.family x τ d

private theorem east_neighbor (graph : Graph x r base) {p q : Loc} (m : p ∈ x.lane d)
    (adj : q ∈ adjacentLoc x true p) : Consecutive (x.lane d) p q := by
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem m
  have nd := lane_nodup graph d
  have off := fun k => (List.nodup_append.mp (eq ▸ nd)).2.2 p k p List.mem_cons_self rfl
  have nxt : adjacentLoc x true p = tail.head? := by
    dsimp only [adjacentLoc]
    rw [lane_side graph m,eq,List.idxOf_append_of_notMem off,List.idxOf_cons_self]
    simp [List.getElem?_append_right,List.head?_eq_getElem?]
  rw [nxt] at adj
  cases tail with
  | nil => cases adj
  | cons v tail =>
    obtain rfl := Option.some.inj (show some v = some q from adj)
    exact ⟨_,_,eq⟩

/-- On the unchanged lane, the old clipped edges are still usable on
the new heap. Each jump reads field nine of the surviving cut row. -/
theorem reverse_path (live : ViewGraph x r base g tab)
    (dir : Direction τ A x d) (ok : A.Legal) (chords : Chords x d) (fallback : Loc)
    (same : y.lane d = x.lane d) (pin : PinnedLane y h d)
    (back : ∀ p ∈ y.lane d, Backlink h p)
    (retained : ∀ c ∈ x.cuts d, ∃ k ∈ y.cuts d,
      k.addr = c.addr ∧ k.left = c.left ∧ k.right = c.right) :
    ∃ loc : Point → Loc, (∀ p ∈ y.lane d, loc (p.eval τ) = p) ∧
      (∀ z ∈ ClippedChain T H, loc z ∈ y.lane d) ∧ Path true T H τ h loc := by
  have chain := dir.source.trans (ok.side_canonical d)
  have nd : ((x.lane d).map (Loc.eval τ)).Nodup := by
    rw [chain];exact (upperChain_increasing _).imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  let loc (z : Point) := if m : ∃ p ∈ x.lane d, p.eval τ = z then m.choose else fallback
  have inv (p) (m : p ∈ x.lane d) : loc (p.eval τ) = p := by
    have yes : ∃ q ∈ x.lane d, q.eval τ = p.eval τ := ⟨_,m,rfl⟩
    rw [show loc (p.eval τ) = yes.choose from dite_eq_left yes]
    exact List.inj_on_of_nodup_map nd yes.choose_spec.1 m yes.choose_spec.2
  have info (a) (ma : a ∈ ClippedChain T H) : loc a ∈ x.lane d ∧ (loc a).eval τ = a := by
    have m := mem_upperChain.mpr (clipped_vertex live.graph dir ok chords ma)
    rw [←chain] at m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    rw [inv _ mp];exact ⟨mp,rfl⟩
  have mem := fun z m => (info z m).1
  rw [same] at back ⊢
  refine ⟨loc,inv,mem,fun z m => (info z m).2,fun _ m => pin.caches _ (same.symm ▸ mem _ m),?_⟩
  have read {p q} (pair : Consecutive (x.lane d) p q) (free : p.shortcut = none) :
      ∃ ca ra rq, h.lookup p.cache = some ca ∧ ca 6 = .ptr p.addr ∧
        h.lookup p.addr = some ra ∧ ra 1 = .ptr q.addr ∧ h.lookup q.addr = some rq ∧
        rq 2 = .ptr q.cache ∧ rq 7 = DCH.Unified.JoinDelete.optPtr q.shortcut := by
    obtain ⟨_,lk,addr⟩ := back _ pair.mem.1
    obtain ⟨pre,tail,eq⟩ := pair
    obtain ⟨_,rd,n,_⟩ := pin.links _ _ _ (same.trans eq)
    obtain ⟨_,rq,_,cache,_,cut⟩ := pin.links (pre++[p]) q tail (by simp [same,eq])
    rw [same] at cut
    exact ⟨_,_,_,lk,addr,rd,n,rq,cache,cut.from_left nd.of_map ⟨_,_,eq⟩ free⟩
  intro a b edge
  change Adjacent _ a b at edge
  rcases edge_cases live.graph dir ok chords edge with adj|⟨c,mc,ea,eb⟩
  · obtain ⟨p,q,pair,rfl,rfl⟩ := from_adjacent (dir.source.trans (ok.side_canonical d)) adj
    rw [inv _ pair.mem.1,inv _ pair.mem.2]
    obtain ⟨_,_,_,lk,addr,rd,n,rq,cache,cut⟩ := read pair (no_link live.graph dir pair.mem.1 edge.1)
    rw [no_link live.graph dir pair.mem.2 edge.2.1] at cut
    exact ⟨_,_,_,_,lk,addr,rd,n,rq,.inl ⟨cut,cache⟩⟩
  obtain ⟨k,mk,ka,kl,kr⟩ := retained c mc
  obtain ⟨_,p,q,br,_,_,lk,_,_,_,ptr⟩ := pin.pins d k mk
  rw [ka] at lk
  rw [same] at br
  have pl := (br.leftTip (kl.symm ▸ (chord_points chords mc).1)).trans (congrArg Loc.point kl)
  have qr := (br.rightTip (kr.symm ▸ (chord_points chords mc).2)).trans (congrArg Loc.point kr)
  have el : p.eval τ = a := (congrArg (TaggedPoint.eval τ) pl).trans ea
  have er : q.eval τ = b := (congrArg (TaggedPoint.eval τ) qr).trans eb
  rw [←el,←er,inv _ br.left,inv _ br.right]
  obtain ⟨w,adj,hit⟩ := tip_adjacent live.graph dir ok chords mc true br.left pl
  have pair := east_neighbor live.graph br.left adj
  obtain ⟨_,_,_,lc,addr,rd,n,rq,_,cut⟩ := read pair (no_link live.graph dir pair.mem.1 (el.symm ▸ edge.1))
  rw [←linked_addr live.graph (inAll pair.mem.2),show linkedCut x w = some c from hit] at cut
  exact ⟨_,_,_,_,lc,addr,rd,n,rq,.inr ⟨_,_,cut,lk,ptr⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
