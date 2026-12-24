module
public import DCH.Unified.Merger.DisjointCoreBack.Pipeline
public import DCH.Unified.Merger.DisjointCoreBack.Graph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open Seeding PerturbCmp SymbolicCreate DisjointCoreCreate Filter

def Plan.band (p : Plan) (b : Bool) := if b then p.right.w else p.left.w

def externalCuts (t : Params) (cs : List SymShortcut) :=
  (cs.filterMap (·.evalOption t)).toFinset

structure Band (w : Renew.Window) (x : Data) (t : Params) (J : Inputs) (b : Bool) where
  prior : Finset Shortcut
  gs : List Overlay.CutGuard
  gaps : List (MarkerGap (J.side (!b)).toFinset (J.side b).toFinset prior)
  dg : ∀ g ∈ w.guards, g.denominatorsNeZero t
  dm : ∀ g ∈ w.gaps, g.denominatorsNeZero t
  guards : List.Forall₂ (fun g cg => g.Matches t cg) w.guards gs
  windows : w.gaps.map (·.eval t) = gaps.map (fun m => (m.lo.1, m.hi.1))
  extents : CreateShortcuts.Extents (J.side b).toFinset prior gs
  markers : ShortcutGuardScan.Increasing (w.markers.map (·.eval t))
  order : (w.vertices.map (·.eval t)).Pairwise (fun p q => p.1 < q.1)
  sorted : gaps.Pairwise (fun l r => l.hi.1 ≤ r.lo.1)
  bounds : ∀ m ∈ gaps, m.lo.1 ≤ m.hi.1
  localRun : ∀ m ∈ gaps,
    let k := MarkerGap.guarded (J.side b).toFinset prior (w.markers.map (·.eval t)).toFinset
    MarkerGap.cutRun ((w.vertices.map (·.eval t)).filter (CreateShortcuts.eligibleAt m k)) =
      m.guardedCut k
  active : ∀ s ∈ prior, s.effective (J.side b).toFinset ∧
    s.Local (upperClosure (J.side (!b)).toFinset) (upperClosure (J.side b).toFinset)
  disjoint : (prior : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure (J.side b).toFinset))
  outside : ∀ m ∈ gaps, ∀ q ∈ w.markers.map (·.eval t), q.1 ∉ m.slab
  exterior : List SymShortcut
  kept : ∀ k ∈ externalCuts t exterior, k.effective (J.side b).toFinset ∧
    k.Local (upperClosure (J.side (!b)).toFinset) (upperClosure (J.side b).toFinset)
  far : (externalCuts t exterior : Set Shortcut).PairwiseDisjoint
    (fun k => k.extent (upperClosure (J.side b).toFinset))
  margin : ∀ k ∈ externalCuts t exterior, ∀ l ∈ symCreateFamily t w.result, k ≠ l →
    Disjoint (k.extent (upperClosure (J.side b).toFinset)) (l.extent (upperClosure (J.side b).toFinset))
  cuts : ((x.cuts b).map Cut.symbolic).Perm (exterior ++ (w.result.1.map (·.cut) ++ w.result.2))
  count : (x.cuts b).length ≤ (J.side b).length
  increasing : ∀ c ∈ x.cuts b, (c.left.eval t).1 < (c.right.eval t).1

theorem Band.family {w x t J b} (a : Band w x t J b) :
    x.family t b = externalCuts t a.exterior ∪ symCreateFamily t w.result := by
    have e := a.cuts.filterMap (fun c : SymShortcut => c.evalOption t)
    rw [List.filterMap_map,List.filterMap_append,List.filterMap_append,List.filterMap_map] at e
    rw [symCreateFamily,externalCuts,← List.toFinset_append,← List.toFinset_append]
    ext k
    rw [Data.family,List.mem_toFinset,List.mem_toFinset]
    exact e.mem_iff

theorem Band.facts {w x t J b} (a : Band w x t J b) (s : w.Sound t) : CutFacts x J t b := by
  obtain ⟨_,_,eq,_,ok,apart,_⟩ := s a.gs a.gaps a.dg a.dm a.guards a.windows a.extents
    a.markers a.order a.sorted a.bounds a.localRun a.active a.disjoint a.outside
  rw [← eq] at ok apart
  refine ⟨a.count,a.increasing,?_,?_⟩
  · rw [a.family]
    exact fun k m => (Finset.mem_union.mp m).elim (a.kept k) (ok k)
  rw [a.family]
  intro k m l n ne
  rcases Finset.mem_union.mp m with mk|mk <;> rcases Finset.mem_union.mp n with ml|ml
  · exact a.far mk ml ne
  · exact a.margin _ mk _ ml ne
  · exact (a.margin _ ml _ mk ne.symm).symm
  exact apart mk ml ne

theorem Joined.sound {p qs rs H} (a : Joined p qs rs H) :
    ∀ᶠ t in levels, ∀ b, (p.band b).Sound t := by
  obtain ⟨_,_,_,⟨_,_,_,_,⟨_,_,l,_,r⟩⟩,_⟩ := a.rows
  filter_upwards [l.sound,r.sound] with t u v
  rintro (_|_)
  · exact u
  exact v

end DCH.Unified.Merger.DisjointCoreBack
