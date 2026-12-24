module
public import DCH.Unified.Merger.TwoPhaseEngine.CellHistory
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Historical PhysMergerStep
namespace Second
variable {τ : Params} {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {scan : StageSource r I J K G b flip p xs f}

abbrev Bands (τ : Params) (scan : StageSource r I J K G b flip p xs f) :=
  SiteBand ((painted τ J G).side (!b)).toFinset ((painted τ J G).side b).toFinset (scan.x.family τ b)

structure HistoryStack (a : Slab τ scan) (raw : List (Bands τ scan)) where
  events : List (PhaseEvent ((painted τ J G).side (!b)).toFinset
    ((painted τ J G).side b).toFinset (scan.x.family τ b))
  count : ℕ
  sites : BySite (sharpWindows ((painted τ J G).side (!b)).toFinset
    (discretize ((painted τ J G).side b).toFinset (scan.x.family τ b)))
    a.w.faces.part.live.bands raw events count

variable {a : Slab τ scan} {raw : List (Bands τ scan)}

theorem HistoryStack.fragments (h : HistoryStack a raw) :
    Fragments (sharpWindows ((painted τ J G).side (!b)).toFinset
      (discretize ((painted τ J G).side b).toFinset (scan.x.family τ b)))
      a.w.faces.p.point.1 a.w.faces.q.point.1 raw h.events h.count :=
  h.sites.concat a.w.faces.part.live.tiling

def HistoryStack.repaired (h : HistoryStack a raw) : Repaired raw :=
  let fr := a.fr
  let cuts := fun k m => (fr.cuts k m).shrink Set.Subset.rfl fr.shrink
  ⟨_,_,_,⟨RoofSite.on_domains fr.gp fr.dis cuts fr.domain,cuts,fr.gp,fr.dis,fr.domain⟩,
    _,h.events,h.count,h.fragments⟩

theorem HistoryStack.packet (h : HistoryStack a raw) : h.repaired.Packet xs.length :=
  packet_of_slab a h.repaired rfl rfl rfl

end Second

end DCH.Unified.Merger.TwoPhaseEngine
