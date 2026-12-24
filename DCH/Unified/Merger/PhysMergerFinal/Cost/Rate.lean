module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Rated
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

open MergerCharges DCH.Merger.Physical
variable {ans : SearchResult} {e' : ExecutedSearch}

open SymbolicBridgeSearch (symBridgeLoop)
variable {item : Event} {pool : Finset Point} {grid : Heap}
theorem windows (lay : HistoricalLayout x root I K u base)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (addr : a.pivot.addr = u p) :
    ∀ᶠ τ in levels, ∃ view graphHeap,
      Window x root graphHeap I (painted τ I K) (painted τ J G) τ a lo hi b view
        ((packet flip b pkt).map (TaggedPoint.eval τ)) := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  have pt : a.pivot.point = real K b p := by
    obtain ⟨left,right,eq⟩ := near.span
    have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
    obtain ⟨v,m,pt,ptr⟩ := lay.logical.names p edit.pivot.1
    have nd := live.graph.unique
    simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
    have same := List.inj_on_of_nodup_map nd.2.1.1.1.1 mp (inAll m) (addr.trans ptr.symm)
    rw [same,pt,edit.pivot.2.1]
  filter_upwards [lay.logical.geometry,edit.geometry] with τ old call
  obtain ⟨pad,cert,_⟩ := old
  obtain ⟨step,gone,_⟩ := call
  have point : a.pivot.eval τ = TieBookWrapper.winner τ I K p := by
    rw [Loc.eval,pt,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  rw [←point] at step gone
  obtain ⟨view,tst,_⟩ := makeView (cert.directions b) near.span step gone
  exact ⟨view,_,live.graph,pad,cert,near,tst,step⟩


def Labelled (y : Data) := ∀ v ∈ y.all, v ∈ y.lane v.side

theorem labelled (rows : ∀ d, ∀ v ∈ y.lane d, v.side = d) : Labelled y := by
  intro v m
  rcases List.mem_append.mp m with left|right
  · rw [rows false _ left];exact left
  rw [rows true _ right];exact right

def Represents (item : Event) (o : OwnerRec) :=
  item.row 0 = .ptr o.leftSrc.node ∧ item.row 1 = .ptr o.rightSrc.node ∧
  DisjointCoreBack.contacts item = some (o.left.node,o.right.node)

theorem Seen.rate (seen : Seen x y lo a.pivot hi phy)
    (lay : HistoricalLayout x root I K u base)
    (mod : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (addr : a.pivot.addr = u p)
    (nd : (y.all.map Loc.node).Nodup) (label : Labelled y)
    (valid : Schedule.Valid grid pool [] item) (clip : LocalSearch.Clipped phy item)
    (located : ∀ᶠ τ in levels, Start.Bridge.Located y item τ)
    (hit : symBridgeLoop item.query.A item.query.B item.query.z item.query.jump
      (item.query.start.size+1) item.query.start = some ans)
    (rep : Represents item o) (mem : [o.left,o.right,o.leftSrc,o.rightSrc] ⊆ y.all) :
    ∀ᶠ τ in levels, let A := painted τ I K
      let B := painted τ J G
      let fresh := (packet flip b pkt).map (TaggedPoint.eval τ)
      o.canonical τ B → o.edge τ ∈ (initialBridges B.left B.right).1 →
      ChargedEdge x lo a.pivot hi τ (o.edge τ) →
      ∃ run, Rated x lo a.pivot hi τ A B fresh ans (o.edge τ) run := by
  filter_upwards [windows lay edit near addr,mod.exact,located,matching valid hit]
    with τ win next loc ok
  obtain ⟨view,graphHeap,W⟩ := win
  intro A B fresh can edge paid
  obtain ⟨d,l,r,m,n,pos,eq,lo',hi'⟩ := loc
  have legal : B.Legal := by unfold B;rw [←W.step.result];exact W.step.edit.result
  have order (d) : DisjointCoreFront.ChainAt (y.lane d) τ (side B d) :=
    ⟨(next d).2.1.trans (legal.side_canonical d),congrArg List.toFinset (next d).2.1⟩
  have lane (z : Loc) (mz : z ∈ y.all) : z.eval τ ∈ side B z.side := by
    rw [←(order _).full,List.mem_toFinset];exact List.mem_map_of_mem (label _ mz)
  have ml := mem (by simp : o.left ∈ [o.left,o.right,o.leftSrc,o.rightSrc])
  have mr := mem (by simp : o.right ∈ [o.left,o.right,o.leftSrc,o.rightSrc])
  have mp := mem (by simp : o.leftSrc ∈ [o.left,o.right,o.leftSrc,o.rightSrc])
  have mq := mem (by simp : o.rightSrc ∈ [o.left,o.right,o.leftSrc,o.rightSrc])
  obtain ⟨opp,event⟩ := can
  have left := lane _ ml
  have right := lane _ mr
  have adj := ((initialBridges_correct B legal _ _).mp edge).1
  have src := event.sources (by rw [opp,side_union]; exact adj) left right
  obtain ⟨⟨i,li,lcut⟩,j,rj,rcut⟩ := pos
  obtain rfl := Word.ptr.inj (li.symm.trans rep.1)
  obtain rfl := Word.ptr.inj (rj.symm.trans rep.2.1)
  obtain ⟨u,mu,eu⟩ := lcut.mem
  obtain ⟨v,mv,ev⟩ := rcut.mem
  have uv : o.leftSrc ∈ y.lane d := by
    have eq := List.inj_on_of_nodup_map nd (inAll mu) mp eu
    exact eq ▸ mu
  have vv : o.rightSrc ∈ y.lane (!d) := by
    have eq := List.inj_on_of_nodup_map nd (inAll mv) mq ev
    exact eq ▸ mv
  have present : o.leftSrc.eval τ ∈ side B d := by
    rw [←(order _).full,List.mem_toFinset]
    exact List.mem_map_of_mem uv
  have sd : o.left.side = d := by
    have here := upperVertices_subset _ src.1
    have dis := W.step.apart'
    cases d <;> cases z : o.left.side
    · rfl
    · rw [z] at here; exact (Finset.disjoint_left.mp dis present here).elim
    · rw [z] at here; exact (Finset.disjoint_left.mp dis here present).elim
    rfl
  have mu' := label _ ml
  have mv' := label _ mr
  rw [opp,sd] at event
  rw [sd] at mu' left
  rw [opp,sd] at mv' right
  have simple (d) : ((y.lane d).map Loc.node).Nodup := by
    rw [Data.all,List.map_append,List.nodup_append] at nd
    cases d
    · exact nd.1
    exact nd.2.1
  obtain ⟨onL,onR⟩ := seen.clipped W mod order clip lcut.sub rcut.sub eq
  obtain ⟨run,pass,answer,fin⟩ := ok (A:=B) (d:=d) (order d) (order (!d))
    (simple d) (simple _) uv vv mu' mv' lcut rcut eq lo' hi' onL onR rep.2.2
  exact ⟨run,W.rated pass answer fin event adj left right paid⟩


end DCH.Unified.Merger.PhysMergerFinal.Cost
