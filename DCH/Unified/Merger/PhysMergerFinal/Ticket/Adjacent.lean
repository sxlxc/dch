module
public import DCH.Unified.Merger.PhysMergerFinal.InnerMeet
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Assemble
import Mathlib.Tactic

/-! Recover both adjacent lane edges from one stored vertex on each side. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Set

private theorem adjacent_locs {lane : List Loc} {τ : Params} {S : Finset Point}
    {p q : Point} (chain : ChainAt lane τ S) (adj : Adjacent (upperVertices S) p q) :
    ∃ l r : Loc, (∃ pre post, lane = pre ++ l :: r :: post) ∧
      l.eval τ = p ∧ r.eval τ = q := by
  obtain ⟨i,hi,rfl⟩ := chain.all (upperVertices_subset _ adj.1)
  obtain ⟨j,hj,rfl⟩ := chain.all (upperVertices_subset _ adj.2.1)
  have lt : i < j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact lt
    · exact (lt_irrefl _ adj.2.2.1).elim
    exact (adj.2.2.1.asymm (chain.lt hj hi gt)).elim
  have eq : j = i+1 := by
    by_contra ne
    have next := chain.edge (i:=i) (by omega)
    exact (chain.lt (i:=i+1) (by omega) hj (by omega)).not_ge
      (adj.2.2.2 _ next.2.1 next.2.2.1)
  subst j
  refine ⟨lane[i],lane[i+1],⟨lane.take i,lane.drop (i+2),?_⟩,rfl,rfl⟩
  rw [←List.drop_eq_getElem_cons hj,←List.drop_eq_getElem_cons hi,List.take_append_drop]

private theorem loc_unique {lane : List Loc} {τ : Params} {S : Finset Point}
    {a b : Loc} (chain : ChainAt lane τ S) (ma : a ∈ lane) (mb : b ∈ lane)
    (same : a.eval τ = b.eval τ) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mb
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((chain.lt hi hj lt).ne (congrArg Prod.fst same)).elim
  · rfl
  exact ((chain.lt hj hi gt).ne (congrArg Prod.fst same.symm)).elim


structure Pair (g : Heap) (a b : Loc) : Prop where
  left : ∃ r, g.lookup a.addr = some r ∧ r 1 = .ptr b.addr ∧ r 2 = .ptr a.cache
  right : ∃ r, g.lookup b.addr = some r ∧ r 3 = .ptr a.addr ∧ r 2 = .ptr b.cache

theorem Pair.mono {a b : Loc} (p : Pair g a b) (inc : Contains g g') : Pair g' a b := by
  obtain ⟨⟨_,r,h⟩,_,t,u⟩ := p
  exact ⟨⟨_,inc _ _ r,h⟩,_,inc _ _ t,u⟩

theorem pair {a c : Loc} {pre post} (eq : w.data.lane sd = pre ++ a :: c :: post) :
    Pair w.ext a c := by
  have pin := front_pinned w.post (base:=w.ext) (fun _ _ r => r) sd
  obtain ⟨r,rd,next_,pt,_⟩ := pin.links _ _ _ eq
  have l : w.data.lane sd = (pre ++ [a]) ++ c :: post := by simpa using eq
  obtain ⟨t,rd',_,pt',prev_,_⟩ := pin.links _ _ _ l
  refine ⟨⟨r,rd,next_,pt⟩,t,rd',?_,pt'⟩
  simpa [Direct.last,DCH.Unified.JoinDelete.optPtr] using prev_

theorem swap (rep : Second.Repaired bands) (mem : e.point.1 ∈ Icc rep.lo rep.hi) :
    ∃ c : EdgeEquality (edited w τ) (oldInner w τ) ∅, c.point = e.point := by
  have gp := rep.geometry.gp
  rw [Finset.union_comm] at gp
  have cuts : ∀ k ∈ (∅ : Finset Shortcut), k.Local (upperClosure (edited w τ)) (upperClosure (oldInner w τ)) :=
    by simp
  have back := RoofSite.on_domains gp rep.geometry.dis.symm cuts
    (fun x m => (rep.geometry.spans x m).symm)
  exact e.exchange rep.geometry.cuts cuts back mem (rep.geometry.spans _ mem).2

def source (east : Bool) (q : Exact.Query) := if east then q.b else q.a

def regQuery (q : Exact.Query) : State :=
  ⟨fun i => if i = high 6 then .ptr q.a.cache else if i = high 7 then .ptr q.b.cache
    else if i = high 8 then .ptr q.c.cache else if i = high 9 then .ptr q.d.cache else .nil,∅⟩

theorem loaded (q : Exact.Query) : Contact.At (regQuery q) q := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> norm_num [bankRegs,reg_saved,regQuery,high,slot,laneReg,Fin.ext_iff]

abbrev Found (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (east : Bool)
    (e : EventAt w τ) (q : Exact.Query) :=
  Contact.Result w.ext east τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e
    (regQuery (Contact.directed east q)) q

structure Read (g : Heap) (east : Bool) (z : BoundRec) (q : Exact.Query) : Prop where
  row : g.lookup z.addr = some (boundRow z)
  vertex : z.vertex = far east q
  line : ∃ l ∈ z.line, g.lookup l.addr = some (lineRow l) ∧
    (if east then l.b else l.a) = source east q
  link : Contact.Node g (source east q)
  sta : Pair g q.a q.b
  cur : Pair g q.c q.d

theorem found (ctx : Nonempty (Stage2Input τ (frontSource w.post))) (rep : Second.Repaired bands)
    (mem : e.point.1 ∈ Icc rep.lo rep.hi)
    (anchor : Decode.Anchor w.data (!b) g east z)
    (faces : Reverse.Faces τ east z e) (inc : Contains w.ext g) :
    ∃ q, Read g east z q ∧ Found w τ east e q := by
  obtain ⟨ctx⟩ := ctx
  obtain ⟨c,same⟩ := swap rep mem
  obtain ⟨_,at_,l,ml,adj,pt⟩ := faces c same
  have along := Exterior.segment_column adj.2.2.1.le pt
  have eq := event_edge_unique upperVertex_x_injective adj e.edge .finite (x:=e.point.1)
    (by rw [same] at along
        exact ⟨lt_of_le_of_ne along.1 (e.no_vertex adj.1),
          lt_of_le_of_ne along.2 (e.no_vertex adj.2.1).symm⟩) e.column
  obtain ⟨l₁,l₂⟩ := Prod.mk.inj eq
  have L : ChainAt (w.data.lane (!b)) τ (oldInner w τ) := ctx.chains _
  have R : ChainAt (w.data.lane b) τ (edited w τ) := ctx.chains _
  obtain ⟨a,d,⟨pre,post,seq⟩,ha,hd⟩ := adjacent_locs L e.edge
  obtain ⟨m,n,⟨pre',post',seq'⟩,hm,hn⟩ := adjacent_locs R c.edge
  have ma : a ∈ w.data.lane (!b) := by simp [seq]
  have md : d ∈ w.data.lane (!b) := by simp [seq]
  have mm : m ∈ w.data.lane b := by simp [seq']
  have mn : n ∈ w.data.lane b := by simp [seq']
  let q : Exact.Query := ⟨a,d,m,n⟩
  have src : source east q ∈ w.data.lane (!b) := by cases east;exact ma;exact md
  have atV : z.vertex ∈ w.data.lane b := by simpa using anchor.1
  have cache (side : Bool) := (front_pinned w.post (base:=w.ext) (fun _ _ r => r) side).caches
  have face : Adjacent (upperVertices (edited w τ)) (m.eval τ) (n.eval τ) := by
    rw [hm,hn];exact c.edge
  have mark : e.point ∈ segment ℝ (m.eval τ) (n.eval τ) := by
    rw [hm,hn,←same];exact c.along
  refine ⟨q,⟨anchor.2.1,?_,⟨_,ml,(anchor.2.2 l ml).1,?_⟩,
    (Contact.nodes (w.post.lanes _) src).mono inc,(pair seq).mono inc,(pair seq').mono inc⟩,
    loaded _,⟨cache _ _ ma,cache _ _ md,cache _ _ mm,cache _ _ mn⟩,⟨ma,md⟩,⟨mm,mn⟩,ha,hd,
    face,mark,inner_intersection rep.geometry.gp rep.geometry.dis e ha hd face mark⟩
  · apply loc_unique R atV
    · cases east;exact mn;exact mm
    cases east <;> simp [far,q,at_,hm,hn]
  apply loc_unique L (anchor.2.2 _ ml).2.1 src
  cases east <;> simp [source,q,l₁,l₂,ha,hd]


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
