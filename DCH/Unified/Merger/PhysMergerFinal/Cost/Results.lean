module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Total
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

variable {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}
  {es : List (Point × Point)}

variable {js : List Job} {old : List Event} {table : Heap}


theorem Resolved.represents (done : Resolved y g phy old (qs.map unpack))
    (rows : ∀ e ∈ old, e.row 0 = e.row 8 ∧ e.row 1 = e.row 9)
    (assign : Assignments y table js old) :
    List.Forall₂ (fun j q => Represents (unpack q) (j.owner 0)) js qs := by
  have same := done.same
  clear done
  induction qs generalizing js old with
  | nil =>
    cases same
    cases js
    · exact .nil
    contradiction
  | cons q qs ih =>
    cases same with
    | @cons e _ old _ match_ tail =>
      cases js with
      | nil => contradiction
      | cons j js =>
        obtain ⟨one,rest⟩ := assign
        obtain ⟨_,eq,_,_,pair⟩ := match_
        obtain ⟨west,east⟩ := rows _ List.mem_cons_self
        exact .cons ⟨(congrFun eq 0).trans (west.trans one.west),
          (congrFun eq 1).trans (east.trans one.east),pair.trans one.pair⟩
          (ih (fun e m => rows e (.tail _ m)) rest tail)

theorem Seen.results (seen : Seen x y lo a.pivot hi phy)
    (lay : HistoricalLayout x root I K u base)
    (mod : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (addr : a.pivot.addr = u p)
    (nd : (y.all.map Loc.node).Nodup) (label : Labelled y)
    (found : ∀ e ∈ qs.map unpack, (∃ base pool, Schedule.Valid base pool [] e) ∧
      Nonempty (LocalSearch.Clipped phy e) ∧ ∀ᶠ τ in levels, Start.Bridge.Located y e τ)
    (hits : List.Forall₂ Sound qs rs)
    (rep : List.Forall₂ (fun j q => Represents (unpack q) (j.owner 0)) js qs)
    (mem : ∀ j ∈ js, j.ends ⊆ y.all) :
    ∀ᶠ τ in levels, let A := painted τ I K
      let B := painted τ J G
      let fresh := (packet flip b pkt).map (TaggedPoint.eval τ)
      (∀ j ∈ js, let o := j.owner 0
        o.canonical τ B ∧ o.edge τ ∈ (initialBridges B.left B.right).1 ∧
          ChargedEdge x lo a.pivot hi τ (o.edge τ)) →
      List.Forall₂ (Results x lo a.pivot hi τ A B fresh) (js.map (fun j => (j.owner 0).edge τ)) rs := by
  induction hits generalizing js with
  | nil => cases rep;exact Eventually.of_forall (fun _ _ => .nil)
  | @cons q r qs rs hit _ ih =>
    cases rep with
    | @cons j _ js _ one rest =>
      obtain ⟨_,_,valid⟩ := (found _ List.mem_cons_self).1
      obtain ⟨⟨clip⟩,loc⟩ := (found _ List.mem_cons_self).2
      obtain ⟨_,ok⟩ := hit
      have single := seen.rate lay mod edit near addr nd label valid clip loc ok.loop one (mem _ List.mem_cons_self)
      have more := ih (fun e m => found e (.tail _ m)) rest (fun z m => mem z (.tail _ m))
      filter_upwards [single,more] with τ rate tail
      intro A B fresh own
      obtain ⟨cert,edge,paid⟩ := own _ List.mem_cons_self
      exact .cons (rate cert edge paid) (tail (fun z m => own z (.tail _ m)))


end DCH.Unified.Merger.PhysMergerFinal.Cost
