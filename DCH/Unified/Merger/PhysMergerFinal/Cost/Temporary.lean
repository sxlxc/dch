module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Touch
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
variable {jump : Bypasses} {i : ℕ} {r : Row}

theorem free_node (tag : Tagged h (y.lane d) (y.jump d))
    (nil : ∀ i dir, y.jump d i dir = none) (m : v ∈ y.lane d) :
    ∃ r, h.lookup v.node = some r ∧ ∀ dir, r (bypassField dir) = .nil := by
  obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp m
  have lk := tag.nodeRow k (by simpa [SymChain.length,model] using lt)
  rw [at_node lt] at lk
  refine ⟨_,lk,fun dir => ?_⟩
  have e : linkWord (atAddr ((y.lane d).map Loc.node)) (y.jump d k dir) = .nil := by
    rw [nil];rfl
  cases dir <;> exact e

theorem Recorded.readable (rec_ : Recorded w x lo a.pivot hi)
    (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (tag : ∀ d, Tagged h (y.lane d) (y.jump d))
    (nil : ∀ d i dir, y.jump d i dir = none) : Readable w h := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨τ,pad,cert,_⟩ := lay.logical.geometry.exists
  intro c act
  obtain ⟨o,m,s,_,ok⟩ := rec_.active act
  have left := (endpoints live.graph pad cert model (owners_mem m) ok).1
  obtain ⟨r,lk,_⟩ := free_node (tag _) (nil _) left
  exact ⟨_,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),s⟩

theorem Recorded.source (rec_ : Recorded w x lo a.pivot hi)
    (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    {k z} (write : Writes w cells i k z) :
    ∃ d dir, i ∈ DisjointCoreFront.nodes y d ∧ k = bypassField dir := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨τ,pad,cert,_⟩ := lay.logical.geometry.exists
  obtain ⟨_,m,dir,act,rfl,eq,_⟩ := rec_.writes.mp write
  have left := (endpoints live.graph pad cert model (owners_mem m) act).1
  exact ⟨_,_,List.mem_map_of_mem left,eq⟩

theorem Effect.untouched {erase} (go : Effect w cells erase h g)
    (off : ∀ k z, ¬Writes w cells i k z) : g.lookup i = h.lookup i := by
  cases lk : h.lookup i with
  | none =>
    rw [Finmap.lookup_eq_none,←Finmap.mem_keys,go.keys,Finmap.mem_keys]
    exact Finmap.lookup_eq_none.mp lk
  | some r =>
    obtain ⟨s,rd,act⟩ := go.read _ _ lk
    rw [rd]
    exact congrArg _ (funext fun k => ((act k).resolve_left
      (fun ⟨z,hit,_⟩ => off k z hit)).2)

theorem Effect.outside {erase} (go : Effect w cells erase h g)
    (rec_ : Recorded w x lo a.pivot hi) (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (off : Away y i) : g.lookup i = h.lookup i := by
  apply go.untouched
  intro k z hit
  obtain ⟨d,_,m,_⟩ := rec_.source lay model hit
  exact off d m

theorem Effect.nullify {t} (set_ : Effect w cells false h g) (erase : Effect w cells true g t)
    (rec_ : Recorded w x lo a.pivot hi) (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (tag : ∀ d, Tagged h (y.lane d) (y.jump d))
    (nil : ∀ d i dir, y.jump d i dir = none) {i r} (lk : h.lookup i = some r) :
    t.lookup i = some r := by
  obtain ⟨s,rd,one⟩ := set_.read i r lk
  obtain ⟨q,out,two⟩ := erase.read i s rd
  rw [out]
  congr 1
  funext k
  rcases two k with ⟨z,hit,val⟩|⟨off,val⟩
  · obtain ⟨d,dir,n,rfl⟩ := rec_.source lay model hit
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp n
    obtain ⟨p,ptr,blank⟩ := free_node (tag d) (nil d) m
    obtain rfl := Option.some.inj (lk.symm.trans ptr)
    exact val.trans (rec_.nodes.zero.trans (blank _).symm)
  exact val.trans ((one k).resolve_left (fun ⟨z,hit,_⟩ => off z hit)).2

theorem Effect.undo (go : Effect w cells false h g)
    (rec_ : Recorded w x lo a.pivot hi) (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (tag : ∀ d, Tagged h (y.lane d) (y.jump d))
    (nil : ∀ d i dir, y.jump d i dir = none) :
    (patch true).Runs ⟨w,g⟩ ⟨w,h⟩ 950 h.keys.card := by
  obtain ⟨t,run,erase⟩ := patch_runs true (w:=w) (h:=g)
    (by unfold Readable; rw [go.keys];exact rec_.readable lay model tag nil)
  have eq : t = h := by
    apply Finmap.ext_lookup
    intro i
    cases lk : h.lookup i with
    | none =>
      rw [Finmap.lookup_eq_none,←Finmap.mem_keys,erase.keys,go.keys,Finmap.mem_keys]
      exact Finmap.lookup_eq_none.mp lk
    | some r => exact go.nullify erase rec_ lay model tag nil lk
  rwa [eq,go.keys] at run

end DCH.Unified.Merger.PhysMergerFinal.Cost
