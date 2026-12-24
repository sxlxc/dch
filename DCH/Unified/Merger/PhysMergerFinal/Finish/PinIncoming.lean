module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinMask
import Mathlib.Tactic

/-! The prior pass erases old pins. The publication pass visits only the new clipped interval. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinCourse
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}

open GraphRows
variable {w : SpineBack.Window} {tab : IncidentTable} {I : Inputs} {G : Finset Point}
  {row : Row} {t : Params} {cols : Columns}


structure Interval (x : Data) (w : SpineBack.Window) : Prop where
  order : spine x = w.sites.full
  lanes : ∀ d, x.lane d = (w.cuts d).full
  track : ∀ d, ∃ pre, course x d = pre ++ (w.clipped d ++ w.stop d)
  clear : ∀ d, w.dirty d = []

theorem Interval.clean (a : Interval x w) (h : Heap) : w.clean h = h := by
  simp [Window.clean,Window.touched,a.clear,Wipe.wipe]

theorem caches (raw : Raw x r tab h) (support : Supported x I G h) : Pin.Caches x h := by
  obtain ⟨_,good⟩ := support.exists
  intro v mv
  obtain ⟨_,lk,_⟩ := raw.cache v mv
  refine ⟨_,lk,?_⟩
  exact (good v mv _ lk).imp_right (fun hit => by
    obtain ⟨_,z,mz,p,_⟩ := hit
    exact ⟨z,mz,p⟩)

theorem Interval.incoming (a : Interval x w)
    (raw : Raw x r tab (w.clean h)) (parts : Pieces x (GraphRows.body x (w.clean h)))
    (ports : Ports x (w.clean h) w)
    (owners : OwnerFrame x tab (w.clean h) w.band.mid)
    (support : Supported x I G (w.clean h))
    (pins : ∀ᶠ t in levels, PinFrame x w t (painted t I G)
      (Axis.columns t (painted t I G) x) (w.clean h)) :
    Incoming x tab w I G r (GraphRows.placed x r tab (w.clean h)) h := by
  have phys := physical raw parts ports.cut
  have routes : w.routes h := by
    intro d
    simp [a.clear,Wipe.Route]
  have tracks (d) := (phys d).interval (a.track d).choose_spec
  exact ⟨routes,⟨a.order,a.lanes,tracks,owners,fun _ => endpoints ports.cut,ports.cache,support,pins⟩,
    raw.unmask (fun _ _ lk _ m => ports.local raw lk m),raw.header,ports.west,ports.fresh⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
