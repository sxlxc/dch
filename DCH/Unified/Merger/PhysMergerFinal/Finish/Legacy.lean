module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MountedRoute
import Mathlib.Tactic

/-! Convert the more restrictive initial splitter certificates into the
mounted form. This also recovers all archive colors in that special case. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open DisjointCoreCreate
open TwoPhaseEngine.Stamp (FreshArchive)
set_option maxRecDepth 4096

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}

variable {x : Data} {core base placed : Heap} {tab : IncidentTable}

theorem fresh_of_repair (a : Repair d I J K G q u u' p x base) : FreshArchive x := by
  intro z m
  obtain ⟨b,mem⟩ := Log.group m
  have facts := a.layout.sites.facts b z mem
  obtain ⟨_,eq⟩ := facts.keys
  exact ⟨by rw [eq,List.length_map],facts.tree.closed⟩

theorem mounted_of_repair (a : Repair d I J K G q u u' p x base)
    (edit : PerturbedEdit I K side q L J G flip)
    (iv : IndexedHull.Interval p.hull (values d J G u') (delivered I J q) x)
    (layout : DisjointCoreBack.Layout x p.hull (values d J G u') (delivered I J q) base) :
    Mounted d I J K G q u u' p x (p.hull.heap (values d J G u') (delivered I J q) base) := by
  refine ⟨layout.graph (a.ready edit).2.1,a.names,a.arcs,a.index,a.base,iv,a.interval,
    ?_,⟨?_,?_⟩,Or.inl (a.layout.stamps.linked a.layout.sites),a.layout.marks⟩
  · intro z mz o mo
    obtain ⟨b,mem⟩ := Log.group mz
    exact ((a.layout.sites.facts b z mem).owner _ mo).2
  · exact fun b z m => (a.layout.sites.facts b z m).span
  exact fun b z m => (a.layout.sites.facts b z m).tree.reach

theorem publish_of_repair (edit : PerturbedEdit I K side q L J G flip)
    (a : Repair d I J K G q u u' p x base) (top : p.hull.root = root)
    (iv : IndexedHull.Interval p.hull (values d J G u') (delivered I J q) x)
    (tracks : Tracks p.x (installed p.jumps p.jobs) core)
    (placement : Placement base placed x.all.toFinset tab)
    (mask : Mask placed (w.clean core) (schedule x))
    (slots : ∀ v ∈ x.all, OwnerSlots x v (tab v)) (index : Origins.Exact x tab)
    (hits : HitIndex x tab)
    (hand : Handoff w (saved job) root job.ext p.frame)
    (ports : Ports p.frame (w.clean core) w.ids)
    (transfer : Transfer side job.x x tab w I J K G h job.ext p.frame p.frame (w.clean core))
    (routes : w.routes (p.hull.heap (values d J G u') (delivered I J q) core)) :
    ∃ base placed, Mounted d I J K G q u u' p x base ∧ Placement base placed x.all.toFinset tab ∧
      Incoming x tab w J G root placed (p.hull.heap (values d J G u') (delivered I J q) core) := by
  have sub := dirtySub transfer.lanes transfer.paths
  have layout := a.tagged (tracks.move (by
    intro d i m
    have n : i ∈ nodes x d := by rw [(a.relabel d).1];exact m
    exact (Hull.tracks a.layout placement d n).trans
      ((Wipe.off (h:=core) (vs:=w.touched) (by
        intro hit
        obtain ⟨v,mv,addr⟩ := List.mem_map.mp hit
        exact nodeOff a.layout d n (addr ▸ areaCache (sub mv)))).symm.trans
      (unmasked mask (nodeOff a.layout d n))).symm))
  have mounted := mounted_of_repair a edit iv layout
  have after_ := Hull.publishPlacement a.layout placement
  have graph := mounted.graph
  rw [top] at graph
  have live : LiveGraph x root _ _ tab := ⟨graph,after_,slots,index,hits⟩
  have geo : ∀ᶠ t in levels, ∃ c, Geometry t (painted t I K) job.x h c :=
    job.post.links.mono fun _ ⟨c,proof,_⟩ => ⟨c,proof⟩
  have entry := transfer.ready ports hand geo a.layout mask live
  have norm := commute (h:=core) a.layout sub
  change w.clean _ = p.hull.heap _ _ (w.clean core) at norm
  rw [←norm] at entry
  exact ⟨_,_,mounted,after_,routes,entry⟩


end DCH.Unified.Merger.PhysMergerFinal.Finish
