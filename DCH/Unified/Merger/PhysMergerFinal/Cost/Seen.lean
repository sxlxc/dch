module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Account
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Match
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

open DCH.Merger.Physical.BridgeCode BypassTable Overlay CutList
variable {e : Point × Point} {view : SpliceView}


variable {fresh : List Point}

open MergerReplace.Search (atAddr model)
variable {L : List Loc} {tag : ℕ → Word} {links : Links} {phy : Heap}

def Seen (x y : Data) (lo v hi : Loc) (g : Heap) :=
  ∀ d, ∀ z ∈ y.lane d, ∃ r, g.lookup z.node = some r ∧ ∀ t ∈ y.lane d, ∀ dir,
    (r (bypassField dir) = .ptr t.node ↔ ∃ o ∈ damageOwners x lo v hi,
      (o.dst dir).side = d ∧ Active lo v hi o dir ∧ o.src dir = z ∧ redirect lo v hi o dir = t)

theorem Effect.seen (go : Effect w cells false h g)
    (rec_ : Recorded w x lo a.pivot hi) (lay : HistoricalLayout x root I K u base)
    (mod : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (nd : (y.all.map Loc.node).Nodup)
    (tag : ∀ d, Tagged h (y.lane d) (y.jump d)) (nil : ∀ d i dir, y.jump d i dir = none) :
    Seen x y lo a.pivot hi g := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨τ,pad,cert,_⟩ := lay.logical.geometry.exists
  intro d z mz
  obtain ⟨r,lk,blank⟩ := free_node (tag d) (nil d) mz
  obtain ⟨q,out,act⟩ := go.read _ _ lk
  refine ⟨q,out,fun t mt dir => ?_⟩
  rcases act (bypassField dir) with ⟨word,hit,val⟩|⟨none,keep⟩
  · obtain ⟨o,own,j,ok,src,f,rfl⟩ := rec_.writes.mp hit
    have same : dir = j := by cases dir <;> cases j <;> first | rfl | contradiction
    subst j
    obtain ⟨left,right⟩ := endpoints live.graph pad cert mod (owners_mem own) ok
    obtain ⟨s,e⟩ := lane_match nd mod edit left mz src
    change q (bypassField dir) = .ptr (redirect lo a.pivot hi o dir).node at val
    constructor
    · intro eq
      exact ⟨o,own,e,ok,s,(lane_match nd mod edit right mt (Word.ptr.inj (val.symm.trans eq))).1⟩
    rintro ⟨z',m,_,_,s',rfl⟩
    obtain rfl := owner_source_unique live.graph lay.logical (owners_mem own) (owners_mem m) (s.trans s'.symm)
    exact val
  constructor
  · rw [keep,blank]
    intro eq; contradiction
  rintro ⟨o,m,_,ok,rfl,rfl⟩
  exact (none _ (rec_.writes.mpr ⟨o,m,dir,ok,rfl,rfl,rfl⟩)).elim

theorem Seen.transport (a : Seen x y lo v hi g)
    (same : ∀ z ∈ y.all, phy.lookup z.node = g.lookup z.node) :
    Seen x y lo v hi phy := by
  intro d z m
  rw [same _ (inAll m)]
  exact a d z m

theorem Seen.cut (a : Seen x y lo v hi phy) {f : LocalSearch.Fence} (live : f.live phy) :
    Seen x y lo v hi (f.cut phy) := by
  intro d z m
  obtain ⟨r,lk,ok⟩ := a d z m
  unfold LocalSearch.Fence.cut
  by_cases right : z.node = f.r
  · rw [right] at lk
    have eq := Option.some.inj (live.2.symm.trans lk)
    rw [right,Finmap.lookup_insert]
    refine ⟨_,rfl,fun t mt dir => ?_⟩
    rw [eq,Function.update_of_ne (show bypassField dir ≠ 3 by cases dir <;> decide)]
    exact ok t mt dir
  rw [Finmap.lookup_insert_of_ne _ right]
  by_cases left : z.node = f.l
  · rw [left] at lk
    have eq := Option.some.inj (live.1.symm.trans lk)
    rw [left,Finmap.lookup_insert]
    refine ⟨_,rfl,fun t mt dir => ?_⟩
    rw [eq,Function.update_of_ne (show bypassField dir ≠ 4 by cases dir <;> decide)]
    exact ok t mt dir
  rw [Finmap.lookup_insert_of_ne _ left]
  exact ⟨_,lk,ok⟩

theorem link_iff (tagged : PtrChainTagged g (atAddr (L.map Loc.node)) tag
    ⟨model (L.map Loc.point),links⟩) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    {r : Row} (lk : g.lookup L[i].node = some r) (dir : Bool) :
    links i dir = some j ↔ r (bypassField dir) = .ptr L[j].node := by
  have bound : i < (model (L.map Loc.point)).length := by simpa [model] using hi
  have m := tagged.nodeRow i bound
  rw [at_node hi] at m
  obtain rfl := Option.some.inj (lk.symm.trans m)
  have aux : links i dir = some j ↔
      linkWord (atAddr (L.map Loc.node)) (links i dir) = .ptr L[j].node := by
    constructor
    · intro eq; rw [eq,linkWord,at_node hj]
    intro hit
    cases e : links i dir with
    | none => rw [e,linkWord] at hit; contradiction
    | some k =>
      have klt := (tagged.directed i bound dir k e).1
      rw [e,linkWord,←at_node hj] at hit
      exact congrArg some (tagged.injective k klt j (by simpa [model] using hj) (Word.ptr.inj hit))
  cases dir <;> exact aux


end DCH.Unified.Merger.PhysMergerFinal.Cost
