module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Protection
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

theorem Effect.guard (go : Effect w cells false h g)
    (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (addr : a.pivot.addr = u p)
    (rec_ : Recorded w x lo a.pivot hi)
    (tag : ∀ d, Tagged h (y.lane d) (y.jump d))
    (nil : ∀ d i dir, y.jump d i dir = none)
    (nd : (y.all.map Loc.node).Nodup)
    {jump : Bypasses} (new_ : ∀ d, Tagged g (y.lane d) (jump d)) :
    ∀ᶠ τ in levels, Start.Bridge.Protected { y with jump := jump } τ (painted τ J G) := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  filter_upwards [lay.logical.geometry,TieBookWrapper.padded edit.pivot.2.2.2 G,
    tests lay edit near addr,edit.geometry] with τ old safe tst geom
  obtain ⟨pad,cert,_⟩ := old
  obtain ⟨view,test⟩ := tst
  intro q mq d i j dir l r hit
  obtain ⟨o,m,ok,e,f,_⟩ :=
    go.active_link rec_ lay model edit nd (tag d) (nil d) (new_ d) l r hit
  change q.1 ∉ Ioo (min ((y.lane d)[i].eval τ).1 ((y.lane d)[j].eval τ).1)
      (max ((y.lane d)[i].eval τ).1 ((y.lane d)[j].eval τ).1)
  rw [e,f]
  exact arm_avoid live.graph pad safe cert near (owners_mem m) ok test geom.1 mq

theorem install (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (addr : a.pivot.addr = u p)
    (rec_ : Recorded w x lo a.pivot hi)
    (tag : ∀ d, Tagged h (y.lane d) (y.jump d))
    (nil : ∀ d i dir, y.jump d i dir = none)
    (nd : (y.all.map Loc.node).Nodup) :
    ∃ patched jump, (patch false).Runs ⟨w,h⟩ ⟨w,patched⟩ 950 h.keys.card ∧
      patched.keys = h.keys ∧ (∀ d, Tagged patched (y.lane d) (jump d)) ∧
      (∀ i, DisjointCoreBack.Away y i → patched.lookup i = h.lookup i) ∧
      (∀ᶠ τ in levels, Start.Bridge.Protected { y with jump := jump } τ (painted τ J G)) ∧
      (patch true).Runs ⟨w,patched⟩ ⟨w,h⟩ 950 h.keys.card := by
  obtain ⟨g,run,go⟩ := patch_runs false (rec_.readable lay model tag nil)
  choose jump new_ using fun d => go.tagged rec_ lay model edit near nd (tag d) (nil d)
  exact ⟨g,jump,run,go.keys,new_,fun _ m => go.outside rec_ lay model m,
    go.guard lay model edit near addr rec_ tag nil nd new_,go.undo rec_ lay model tag nil⟩

end DCH.Unified.Merger.PhysMergerFinal.Cost
