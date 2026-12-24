module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Seen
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

theorem Seen.onChain (seen : Seen x y lo a.pivot hi g)
    (W : Window x root base I A B τ a lo hi b view fresh)
    (mod : Forecast x y I J K G b flip a lo hi pkt vs)
    (order : DisjointCoreFront.ChainAt (y.lane d) τ (side B d))
    (sub : L.Sublist (y.lane d))
    (tagged : PtrChainTagged g (atAddr (L.map Loc.node)) tag ⟨model (L.map Loc.point),links⟩) :
    On τ (bank x lo a.pivot hi τ d) L links := by
  have ord := upperChain_increasing (side B d)
  rw [←order.order] at ord
  have nd := ord.imp (fun h eq => (ne_of_lt h) (congrArg Prod.fst eq))
  have uniq : ((y.lane d).map (Loc.eval τ)).Nodup := nd
  rw [List.pairwise_map] at ord
  have strict := List.pairwise_iff_getElem.mp (ord.sublist sub)
  intro i mi dir j
  have mz := sub.subset (List.getElem_mem mi)
  obtain ⟨r,lk,ok⟩ := seen d _ mz
  constructor
  · intro jump
    have m' := tagged.directed i (by simpa [model] using mi) dir j jump
    have mj : j < L.length := by simpa [model] using m'.1
    obtain ⟨o,mem,sd,act,eq,eq'⟩ := (ok _ (sub.subset (List.getElem_mem mj)) dir).mp
      ((link_iff tagged mi mj lk dir).mp jump)
    exact ⟨mj,(bank_mem W.cert).mpr ⟨o,mem,dir,sd,act,by rw [eq,eq']⟩,m'.2⟩
  rintro ⟨mj,key,at_⟩
  obtain ⟨o,mem,j',sd,act,eq⟩ := (bank_mem W.cert).mp key
  obtain ⟨left,right⟩ := endpoints W.graph W.pad W.cert mod (owners_mem mem) act
  rw [sd] at left right
  have mt := sub.subset (List.getElem_mem mj)
  have es := List.inj_on_of_nodup_map uniq left mz (congrArg Prod.fst eq.symm)
  have et := List.inj_on_of_nodup_map uniq right mt (congrArg Prod.snd eq.symm)
  have ord' := direction W.graph W.pad W.cert W.near (owners_mem mem) act
  rw [es,et] at ord'
  have agree : j' = dir := by
    cases j' <;> cases dir
    · rfl
    · exact ((strict i j mi mj at_).not_ge (le_of_lt ord')).elim
    · exact ((strict j i mj mi at_).not_ge (le_of_lt ord')).elim
    rfl
  subst j'
  exact (link_iff tagged mi mj lk dir).mpr ((ok _ mt dir).mpr ⟨o,mem,sd,act,es,et⟩)

open Start.Bridge (ask)
theorem Seen.clipped (seen : Seen x y lo a.pivot hi phy)
    (W : Window x root base I A B τ a lo hi b view fresh)
    (mod : Forecast x y I J K G b flip a lo hi pkt vs)
    (order : ∀ d, DisjointCoreFront.ChainAt (y.lane d) τ (side B d))
    {item : Event} {R : List Loc} {r : Links}
    (clip : LocalSearch.Clipped phy item)
    (l : L.Sublist (y.lane d)) (q : R.Sublist (y.lane (!d)))
    (eq : item.query = ask L R links r item.query.z item.query.sep) :
    On τ (bank x lo a.pivot hi τ d) L links ∧ On τ (bank x lo a.pivot hi τ (!d)) R r := by
  obtain ⟨ta,tb,left,right,_⟩ := clip.chains
  rw [eq] at left right
  have fresh := seen.cut clip.live
  exact ⟨fresh.onChain W mod (order _) l left,fresh.onChain W mod (order _) q right⟩


end DCH.Unified.Merger.PhysMergerFinal.Cost
