module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedEdges
import Mathlib.Tactic

/-! The physical route follows the consecutive pairs of the published hull, with the owner index supplied by the commit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

open PerturbCmp
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {t : Params} {l r : Loc}
  {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point} {o : OwnerRec}
  {root : ℕ} {y : Data}
  {tab : IncidentTable} {i : IncidentRec}
def Interval (z : Hull.Window) (v : TieBookWrapper.Data) (ps : List Point) (x : Data) : Prop :=
  ∃ left right, x.hull.map Loc.addr = left ++ z.pre :: (Hull.ids v ps ++ z.post :: right)


open MergerReplace.Search (atAddr)
open TaggedBridgeSearch (taggedRow)

def Reads (h g : Heap) : Prop :=
  ∀ {i j w}, Field h i j w → (j.val < 6 ∨ j.val < 8 ∧ w ≠ .nil) → Field g i j w

/-- The reconstruction reads through a compressed lane.  Word seven is
still available on index nodes and caches. -/
def ReadsAt (x : Data) (h g : Heap) : Prop :=
  ∀ {i j w}, Field h i j w → (j.val < 6 ∨ j.val < 8 ∧ w ≠ .nil) →
    (j = 7 → i ∉ x.all.map Loc.addr) → Field g i j w

theorem Reads.atLoc {x : Data} (a : Reads h g) : ReadsAt x h g :=
  fun lk ok _ => a lk ok

variable {core : Heap}

structure Commit (y x : Data) (root : ℕ) (h g core : Heap) (tab : IncidentTable)
    (j : Bypasses) : Prop where
  graph : Graph y root h
  placed : Placement h g y.all.toFinset tab
  slots : ∀ v ∈ y.all, OwnerSlots y v (tab v)
  same : ∀ d, nodes y d = nodes x d
  keep : ReadsAt y g core
  tracks : Tracks x j core

namespace Commit
variable (state : Commit y x root h g core tab j)
include state

theorem index (m : l ∈ y.all) : Field core l.addr 6 (.ptr (tab l).addr) := by
  obtain ⟨_,_,rd,_⟩ := state.graph.baseRows m
  exact state.keep ⟨_,state.placed.loc _ (List.mem_toFinset.mpr m) _ rd,rfl⟩ (.inr ⟨by decide,by simp⟩) (by intro e; contradiction)

theorem point (m : l ∈ y.all) : PointAt x core l.addr := by
  obtain ⟨_,lk,_⟩ := state.index m
  refine ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),?_⟩
  intro b hit
  rw [← state.same] at hit
  obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
  have nd := (List.nodup_cons.mp state.graph.unique).2
  simp only [List.nodup_append] at nd
  exact nd.1.1.2.2 _ (List.mem_append_left _ (List.mem_map_of_mem m)) _
    (List.mem_map_of_mem (inAll mem)) eq.symm

theorem tag (m : r ∈ y.all) : Field core r.node 7 (.ptr r.addr) := by
  obtain ⟨k,hi,hit,eq⟩ := locate_node state.graph m
  have lk := (state.graph.lanes r.side).tagged.nodeRow k hi
  have field : Field h r.node 7 (.ptr r.addr) := by
    rw [← eq]
    refine ⟨_,lk,?_⟩
    simp [taggedRow,atAddr,hit]
  obtain ⟨_,rd,val⟩ := field
  have nd := (List.nodup_cons.mp state.graph.unique).2
  simp only [List.nodup_append] at nd
  have off := nd.1.1.2.2
  have live := state.placed.keep _ (Finmap.mem_of_lookup_eq_some rd) (by
    intro w n
    have mw := List.mem_toFinset.mp n
    have node := List.mem_map_of_mem (f:=Loc.node) m
    exact ⟨(off _ (List.mem_append_left _ (List.mem_map_of_mem mw)) _ node).symm,
      (off _ (List.mem_append_right _ (List.mem_map_of_mem mw)) _ node).symm⟩)
  exact state.keep ⟨_,live.trans rd,val⟩ (.inr ⟨by decide,by simp⟩)
    (fun _ hit => off _ (List.mem_append_left _ hit) _ (List.mem_map_of_mem m) rfl)

theorem contact (m : r ∈ y.all) : ∃ u : Loc, Hull.Contact x u ∧ u.node = r.node ∧ u.addr = r.addr := by
  obtain ⟨d,md⟩ : Hull.Contact y r := by
    rcases List.mem_append.mp m with ml|mr
    · exact ⟨false,ml⟩
    exact ⟨true,mr⟩
  have mx : r.node ∈ nodes x d := (state.same d) ▸ List.mem_map_of_mem (f:=Loc.node) md
  obtain ⟨u,mu,eq⟩ := List.mem_map.mp mx
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mu
  have hi : k < (path x d).length := by simp [path_length,nodes,hk]
  have lk := (state.tracks.lane d).nodeRow k hi
  have rd : addr x d k = r.node := by simp [addr,nodes,atAddr,hk,eq]
  obtain ⟨_,lk',val⟩ := state.tag m
  rw [←rd,lk] at lk'
  cases Option.some.inj lk'
  exact ⟨_,⟨d,List.getElem_mem hk⟩,eq,Word.ptr.inj (by
    simpa [taggedRow,tags,atAddr,hk] using val)⟩

theorem move {n : ℕ} {k : Fin 10} {w : Word} (lk : Field h n k w) (small : k.val < 6) :
    Field core n k w := by
  obtain ⟨r,rd,val⟩ := lk
  apply state.keep _ (.inl small) (by omega)
  by_cases loc : ∃ u ∈ y.all, n = u.addr
  · obtain ⟨u,m,rfl⟩ := loc
    exact ⟨_,state.placed.loc u (List.mem_toFinset.mpr m) _ rd,
      (Function.update_of_ne (show k ≠ 6 by omega) ..).trans val⟩
  by_cases ca : ∃ u ∈ y.all, n = u.cache
  · obtain ⟨u,m,rfl⟩ := ca
    obtain rfl := Option.some.inj (rd.symm.trans (state.graph.baseRows m).1)
    exact ⟨_,state.placed.cache _ (List.mem_toFinset.mpr m),
      (Function.update_of_ne (show k ≠ 7 by omega) ..).trans val⟩
  exact ⟨_,(state.placed.keep _ (Finmap.mem_of_lookup_eq_some rd) (fun w n =>
    ⟨fun e => loc ⟨w,List.mem_toFinset.mp n,e⟩,fun e => ca ⟨w,List.mem_toFinset.mp n,e⟩⟩)).trans rd,val⟩

theorem advance (logic : BareLogical y I H u) (edge : Consecutive y.hull l r) :
    Advance x core l.addr r.addr := by
  have sk := state.graph
  have mem := sk.hull edge.mem.1
  have pos := state.slots l mem
  refine ⟨_,state.index mem,?_⟩
  have read := state.placed.rows _ (List.mem_toFinset.mpr mem)
  cases eq : (tab l).contactLeft with
  | none =>
    obtain ⟨d,left,right,cut⟩ := via_lane sk logic edge pos eq
    have hl : left.length < (y.lane d).length := by simp [cut]
    have hit : (y.lane d)[left.length] = l := by simp [cut]
    obtain ⟨_,_,_,_,_,_,row⟩ := (sk.lanes d).cells left.length hl
    rw [hit] at row
    refine .inl ⟨state.keep ⟨_,read,by change optPtr (tab l).contactLeft = _;rw [eq];rfl⟩
      (.inl (by decide)) (by intro h;contradiction),state.move ⟨_,row,?_⟩ (by decide)⟩
    change DisjointCore.next _ _ = _
    simp [DisjointCore.next,cut,optPtr]
  | some k =>
    obtain ⟨o,mo,le,rfl⟩ := (slot_iff pos).mp eq
    obtain ⟨⟨w,row⟩,_,mr⟩ := owner_at sk mo
    have near := via_owner sk logic edge mo le
    obtain ⟨q,contact,eqn,eqa⟩ := state.contact mr
    exact .inr ⟨o.addr,q,state.keep ⟨_,read,by change optPtr (tab l).contactLeft = _;rw [eq];rfl⟩
      (.inl (by decide)) (by intro h;contradiction),state.move ⟨_,row,by rw [eqn];rfl⟩ (by decide),contact,
      eqa.trans (congrArg Loc.addr near)⟩

end Commit

private theorem adjacent {ys : List Loc} {left right : List ℕ}
    (cut : ys.map Loc.addr = left ++ a :: b :: right) :
    ∃ p q, Consecutive ys p q ∧ p.addr = a ∧ q.addr = b := by
  induction left generalizing ys with
  | nil =>
    match ys with
    | [] | [_] => simp at cut
    | p::q::ys =>
      simp only [List.map_cons,List.nil_append,List.cons.injEq] at cut
      exact ⟨p,q,⟨[],ys,rfl⟩,cut.1,cut.2.1⟩
  | cons u us ih =>
    cases ys with
    | nil => simp at cut
    | cons p ys =>
      obtain ⟨q,r,⟨u,v,rfl⟩,eq,eq'⟩ := ih (List.cons.inj cut).2
      exact ⟨q,r,⟨p::u,v,rfl⟩,eq,eq'⟩


theorem Commit.route_before (ctx : Commit y x root h g core tab j)
    (logic : BareLogical y I H u) (iv : Interval z v ps y) :
    Path x core z.pre z.post (z.edges v ps) := by
  obtain ⟨left,right,cut⟩ := iv
  have sk := ctx.graph
  have live {w : Loc} (m : w ∈ y.hull) : PointAt x core w.addr := ctx.point (sk.hull m)
  suffices ∀ a xs left, y.hull.map Loc.addr = left ++ a :: (xs ++ z.post :: right) →
      Path x core a z.post (Hull.chain a z.post xs) from this _ _ _ cut
  intro a xs
  induction xs generalizing a with
  | nil =>
    intro left cut
    obtain ⟨l,r,adj,rfl,eq⟩ := adjacent cut
    have diff : l.addr ≠ z.post := by
      have unique := sk.simple
      rw [cut,List.nodup_append,List.nodup_cons] at unique
      exact fun e => unique.2.1.1 (e.symm ▸ List.mem_cons_self)
    have step := ctx.advance logic adj
    have hit := live adj.mem.2
    rw [eq] at step hit
    exact .next (live adj.mem.1) diff step (.stop hit)
  | cons b xs ih =>
    intro left cut
    obtain ⟨l,r,adj,rfl,rfl⟩ := adjacent cut
    have diff : l.addr ≠ z.post := by
      have unique := sk.simple
      rw [cut,List.nodup_append,List.nodup_cons] at unique
      exact fun e => unique.2.1.1 (by simp [e])
    have step := ctx.advance logic adj
    exact .next (live adj.mem.1) diff step (ih _ (left ++ [l.addr]) (by simp [cut]))

theorem Commit.route (ctx : Commit y x root h g core tab j)
    (logic : Logical y I H u) (iv : Interval z v ps y) :
    Path x core z.pre z.post (z.edges v ps) :=
  ctx.route_before logic.bare iv

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
