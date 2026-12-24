module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Install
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

variable {es : List Event} {k t : Heap} {qs : List Ticket} {rs : List SearchResult}
  {jobs : List Job}

theorem reset (go : Effect w cells false h g) (rec_ : Recorded w x lo a.pivot hi)
    (lay : HistoricalLayout x root I K u base)
    (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (tag : ∀ d, Tagged h (y.lane d) (y.jump d))
    (nil : ∀ d i dir, y.jump d i dir = none)
    (free : ∀ i ∈ es.map Event.slot ++ dividers es, Away y i)
    (done : Drained es g k qs rs) :
    ∃ t, (patch true).Runs ⟨w,k⟩ ⟨w,t⟩ 950 k.keys.card ∧ Drained es h t qs rs := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨τ,pad,cert,_⟩ := lay.logical.geometry.exists
  have off (d) (v : Loc) (m : v ∈ y.lane d) : v.node ∉ es.map Event.slot ++ dividers es :=
    fun hit => free _ hit d (List.mem_map_of_mem m)
  have ok : Readable w k := by
    intro c yes
    obtain ⟨o,m,s,_,act⟩ := rec_.active yes
    obtain ⟨left,_⟩ := endpoints live.graph pad cert model (owners_mem m) act
    obtain ⟨r,lk,_⟩ := free_node (tag _) (nil _) left
    refine ⟨_,?_,s⟩
    rw [done.domain,go.keys,Finset.mem_sdiff,List.mem_toFinset]
    exact ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),
      fun mem => off _ _ left (List.mem_append_left _ mem)⟩
  obtain ⟨t,run,erase⟩ := patch_runs true ok
  refine ⟨t,run,done.order,done.hits,by rw [erase.keys,done.domain,go.keys],?_,?_⟩
  · intro i m n
    have kept := done.keep i m n
    cases lk : h.lookup i with
    | none =>
      rw [Finmap.lookup_eq_none,←Finmap.mem_keys,erase.keys,done.domain,go.keys,Finset.mem_sdiff]
      exact fun h => Finmap.lookup_eq_none.mp lk (Finmap.mem_keys.mp h.1)
    | some r =>
      obtain ⟨s,rd,one⟩ := go.read i r lk
      obtain ⟨q,out,two⟩ := erase.read i s (kept.trans rd)
      rw [out]
      apply congrArg some
      funext f
      rcases two f with ⟨z,hit,val⟩|⟨miss,val⟩
      · obtain ⟨d,dir,n',rfl⟩ := rec_.source lay model hit
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n'
        obtain ⟨s',ptr,blank⟩ := free_node (tag d) (nil d) mv
        obtain rfl := Option.some.inj (lk.symm.trans ptr)
        exact val.trans (rec_.nodes.zero.trans (blank _).symm)
      exact val.trans ((one f).resolve_left (fun ⟨z,hit,_⟩ => miss z hit)).2
  intro z mz
  have sep : Collect.sep z ∈ dividers es := by
    rw [←done.order,dividers,List.map_map]
    exact List.mem_map_of_mem (List.of_mem_zip mz).1
  have away := free _ (List.mem_append_right _ sep)
  obtain ⟨r,lk,rd⟩ := done.records z mz
  exact ⟨r,(go.outside rec_ lay model away).symm.trans lk,
    (erase.outside rec_ lay model away).trans rd⟩

end DCH.Unified.Merger.PhysMergerFinal.Cost
