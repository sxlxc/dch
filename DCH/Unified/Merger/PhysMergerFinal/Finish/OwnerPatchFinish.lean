module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchPlan
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceReset
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinProjection
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open GraphRows SpineCore.Init SpineCore.Init.Cross
open TieBookWrapper (Row)
variable {x : Data} {root i : ℕ} {h g k : Heap} {tab : IncidentTable}
  {v : Saved} {dest : Map} {r : Row} {w : SpineBack.Window} {I : Inputs} {G : Finset Point}

open PinCourse
open Start.Ticket (caption)
variable {base : Heap}

theorem Plan.finish (plan : Plan x tab h w.band.mid v) (graph : Graph x root base)
    (ord : Interval x w) (raw : Raw x root tab h) (parts : Pieces x (GraphRows.body x (canonical x h)))
    (circuit : Circuit x h w) (both : PinsOnly x h k) (support : Supported x I G k)
    (pins : ∀ᶠ t in levels, PinFrame x w t (painted t I G)
      (Axis.columns t (painted t I G) x) k) :
    ∃ dst dest, Returns v k dst ∧ Effect k dst v dest keys ∧
      (∀ i ∈ x.all.map Loc.addr, dst.lookup i = h.lookup i) ∧
      Incoming x tab w I G root (GraphRows.placed x root tab (canonical x h)) (canonical x dst) := by
  obtain ⟨dest,ready,lands,agree,frame⟩ := plan.active
  obtain ⟨dst,effect,ret⟩ := run (ready.pins both) agree
  refine ⟨dst,dest,ret,effect,?_⟩
  have a := effect.rewire lands
  have out := effect.circuit lands plan.tokens graph ord (circuit.move ord parts.unique both)
  have now := a.raw (both.raw raw)
  refine ⟨fun i m => (a.loc parts.unique m).trans (both.loc parts.unique m),?_⟩
  have sup : Supported x I G (canonical x dst) := by
    filter_upwards [support] with t good
    exact good.move fun _ m => (cache_canonical parts.unique (List.mem_map_of_mem m)).trans
      (a.cache graph m)
  have ar := a.restore parts.unique
  have br := both.restore parts.unique
  have fresh : Pieces x (GraphRows.body x (canonical x dst)) := by rwa [ar.body_eq,br.body_eq]
  have sub : w.sites.full ⊆ x.both := by rw [←ord.order];exact (spine_scan x).sub
  have own : OwnerFrame x tab (canonical x dst) w.band.mid := by
    intro o mo d quiet other
    obtain ⟨row,lk,eq⟩ := frame.frame parts.unique both effect o mo d quiet other
    exact ⟨_,(owner_canonical parts.unique mo).trans lk,eq⟩
  have pass := ord.incoming (h:=canonical x dst) (tab:=tab) (r:=root) (I:=I) (G:=G)
  simp only [ord.clean] at pass
  rw [←br.placed_eq,←ar.placed_eq]
  apply pass now.canonical fresh ((out.restore sub parts.unique).ports now.canonical sup) own sup
  filter_upwards [pins] with t ok
  intro d P l m pin me mf z mz mz'
  refine (ok d P l m pin me mf z mz mz').imp_right ?_
  rintro ⟨miss,r,lk,pt⟩
  exact ⟨miss,_,(cache_canonical parts.unique (List.mem_map_of_mem (inAll m))).trans
    ((a.cache graph (inAll m)).trans lk),pt⟩

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
