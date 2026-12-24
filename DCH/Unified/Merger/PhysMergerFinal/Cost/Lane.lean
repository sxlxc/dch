module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Temporary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreWindow SpineCore SpineFront PerturbCmp Filter
open TieBookWrapper (Name)
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open Start.Bridge (side hull_of_side union_sides)
open Set

variable {x y : Data} {h g base : Heap} {root : ℕ} {I J A B : Inputs} {K G : Finset Point}
  {u : Name} {w : Words} {a : Anchors} {lo hi v : Loc} {b flip d dir : Bool}
  {pkt : List Point} {vs : List Loc} {p : Point} {o : OwnerRec} {τ : Params} {j : Fin 6}

open MergerReplace.Search (atAddr model)
variable {l r : List Loc} {q : Row} {i j : ℕ}

theorem pointsto_next (order : DisjointCoreFront.ChainAt (y.lane d) τ (side B d))
    (chain : y.lane d = l ++ v::r) {z : Loc} (m : z ∈ y.lane d)
    (go : if dir then (v.eval τ).1 < (z.eval τ).1 else (z.eval τ).1 < (v.eval τ).1) :
    pointsTo (if dir then r else l) (.ptr z.node) := by
  have ord := upperChain_increasing (side B d)
  rw [← order.order,List.pairwise_map,chain,List.pairwise_append,List.pairwise_cons] at ord
  have low (m : z ∈ l) := ord.2.2 _ m _ List.mem_cons_self
  have high (m : z ∈ r) := ord.2.1.1 _ m
  refine .inr ⟨z,?_,rfl⟩
  rw [chain,List.mem_append,List.mem_cons] at m
  cases dir
  · change (z.eval τ).1 < (v.eval τ).1 at go
    rcases m with a|rfl|a
    · exact a
    · exact (lt_irrefl _ go).elim
    exact (go.not_ge (high a).le).elim
  change (v.eval τ).1 < (z.eval τ).1 at go
  rcases m with a|rfl|a
  · exact (go.not_ge (low a).le).elim
  · exact (lt_irrefl _ go).elim
  exact a

theorem lane_match (nd : (y.all.map Loc.node).Nodup)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    {u v : Loc} {d e : Bool} (m : u ∈ y.lane d) (n : v ∈ y.lane e)
    (eq : u.node = v.node) : u = v ∧ d = e := by
  obtain rfl := List.inj_on_of_nodup_map nd (inAll m) (inAll n) eq
  obtain ⟨τ,pad,now⟩ := ((TieBookWrapper.padded edit.pivot.2.2.2 G).and model.exact).exists
  have one := List.mem_map_of_mem (f:=Loc.eval τ) m
  have two := List.mem_map_of_mem (f:=Loc.eval τ) n
  rw [(now d).2.1] at one
  rw [(now e).2.1] at two
  refine ⟨rfl,?_⟩
  cases d <;> cases e <;> try rfl
  · exact (Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr one)
      (List.mem_toFinset.mpr two)).elim
  exact (Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr two)
      (List.mem_toFinset.mpr one)).elim

theorem Recorded.correct
    (rec_ : Recorded w x lo a.pivot hi) (lay : HistoricalLayout x root I K u base)
    (model₀ : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (near : DisjointCoreFront.Neighbors x b a lo hi)
    (nd : (y.all.map Loc.node).Nodup) (eq : y.lane d = l ++ v::r)
    (dir) {z} (hit : Writes w cells v.node (bypassField dir) z) :
    pointsTo (if dir then r else l) z := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨τ,⟨pad,cert,_⟩,after_,now⟩ := (lay.logical.geometry.and
    ((TieBookWrapper.padded edit.pivot.2.2.2 G).and model₀.exact)).exists
  have order (k) : DisjointCoreFront.ChainAt (y.lane k) τ (side (painted τ J G) k) := by
    have eq := (now k).2.1
    exact ⟨eq.trans (after_.legal.side_canonical k),congrArg List.toFinset eq⟩
  have m : v ∈ y.lane d := by simp [eq]
  obtain ⟨o,owner,t,a,src,f,rfl⟩ := rec_.writes.mp hit
  have same : dir = t := by cases dir <;> cases t <;> first | rfl | contradiction
  subst t
  have old := owners_mem owner
  obtain ⟨s,t⟩ := endpoints live.graph pad cert model₀ old a
  obtain ⟨rfl,rfl⟩ := lane_match nd model₀ edit s m src
  exact pointsto_next (order _) eq t (direction live.graph pad cert near old a)

private theorem replace_links (a b : Word) :
    Function.update (Function.update (searchRow v (before l) (after r) .nil .nil) 5 a) 6 b =
      searchRow v (before l) (after r) a b := by
  funext i
  fin_cases i <;> simp +decide [searchRow]

private theorem row_make (q t : Row)
    (stable : ∀ k : Fin 10, k ≠ 5 → k ≠ 6 → q k = t k) :
    q = Function.update (Function.update t 5 (q 5)) 6 (q 6) := by
  funext k
  by_cases b : k = 6
  · simp [b]
  by_cases a : k = 5
  · simp +decide [a]
  simp [b,a,stable _ a b]

theorem Effect.tagged (go : Effect w cells false h g)
    (rec_ : Recorded w x lo a.pivot hi) (lay : HistoricalLayout x root I K u base)
    (model₀ : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (near : DisjointCoreFront.Neighbors x b a lo hi)
    (nd : (y.all.map Loc.node).Nodup) (tag : Tagged h (y.lane d) (y.jump d))
    (nil : ∀ i dir, y.jump d i dir = none) : ∃ j, Tagged g (y.lane d) j := by
  apply TaggedLane.assemble tag.nd
  intro l v r eq
  have lk := tag.nodeRow l.length (by simp [SymChain.length,model,eq])
  rw [TaggedLane.row_eq eq,show atAddr ((y.lane d).map Loc.node) l.length =
    v.node by simp [atAddr,eq],nil,nil] at lk
  change h.lookup v.node = some (searchRow v (before l) (after r) .nil .nil) at lk
  obtain ⟨q,out,act⟩ := go.read _ _ lk
  have points (dir) : pointsTo (if dir then r else l) (q (bypassField dir)) := by
    rcases act (bypassField dir) with ⟨z,hit,val⟩|⟨_,keep⟩
    · rw [val];exact rec_.correct lay model₀ edit near nd eq dir hit
    rw [keep]
    cases dir <;> exact .inl rfl
  refine ⟨q 5,q 6,points false,points true,?_⟩
  rw [out]
  apply congrArg some
  rw [←replace_links]
  apply row_make
  intro k five six
  exact ((act k).resolve_left (by
    rintro ⟨z,⟨c,_,_,_,rfl,_⟩,_⟩
    cases e : c.2
    · exact five (by simp [e,bypassField])
    exact six (by simp [e,bypassField]))).2

end DCH.Unified.Merger.PhysMergerFinal.Cost
