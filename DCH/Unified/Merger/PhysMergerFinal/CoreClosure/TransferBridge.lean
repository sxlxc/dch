module
public import DCH.Unified.Merger.SpineBack.Input
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.CoverageBridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CoreClosure
open DCH.Merger DCH.Unified.JoinDelete DisjointCore DisjointCoreFront DisjointCoreBack
open PerturbCmp Filter GuardWindowBridge Schedule SpineCore SpineCore.Init
open Historical Overlay Set
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name values delivered)
open scoped Classical

/-- Build the transfer using the recovery split for new and carried contacts. -/
theorem transfer_of_parts {side : Bool} {old y : Data} {tab : IncidentTable}
    {w : SpineBack.Window} {I J : Inputs} {K G : Finset Point}
    {prior detached threadedHeap source h : Heap}
    (order : spine y = w.sites.full)
    (lanes : ∀ d, y.lane d = (w.cuts d).full)
    (paths : ∀ d, SpineBack.Track y d (w.clipped d) (w.stop d))
    (owners : SpineBack.OwnerFrame y tab h w.band.mid)
    (ends : ∀ d, SpineBack.CutFrame y d (w.cuts d).mid h)
    (caches : Pin.Caches y h)
    (support : Supported y J G h)
    (outer : SpineBack.Ports detached source (w.left ++ w.right))
    (inner : SpineBack.Ports threadedHeap source w.fresh)
    (contacts : ∀ᶠ t in levels, ∀ c, Geometry t (painted t I K) old prior c →
      ∀ d, ∀ P : SpineBack.PairAt t (painted t J G) y d, ∀ v ∈ y.lane d,
        PinnedVertex t (painted t J G) y d v →
        (v.eval t).1 ∈ Icc P.e.point.1 P.f.point.1 →
        (v.eval t).1 ∈ forwardZone ((painted t J G).side (!d)).toFinset
          ((painted t J G).side d).toFinset (y.family t d) →
        ∀ z ∈ spine y, (v.eval t).1 ∈
          Ico ((Axis.columns t (painted t J G) y).lo z) ((Axis.columns t (painted t J G) y).hi z) →
        (v ∈ w.clipped d ∧ z ∈ w.band.mid) ∨
          (v ∉ w.clipped d ∧
            CorrespBridge.FringeSurvival side old y t (painted t I K) (painted t J G) c prior h d v z)) :
    SpineBack.Transfer side old y tab w I J K G prior detached threadedHeap source h := by
  refine ⟨order, lanes, paths, owners, ends, caches, support, outer, inner, ?_⟩
  filter_upwards [contacts] with t split c geom
  exact CorrespBridge.coverage_of_fringe_split geom.order (split c geom)

/-- Assemble the correspondence from the stage data and the row witnesses
for each completed join. -/
def correspondence_of_parts {d : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point}
    {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {k workFront workTP : ℕ}
    {p : Plan} {f : Heap} {w : SpineBack.Window} {old : Data} {prior detached threadedHeap : Heap}
    (stages : Stages p) (edit : PerturbedEdit I K side q L J G flip)
    (logic : Logical old I K u) (price : k = charge I old) (root : p.hull.root = r)
    (dir : DirStored10 d f J.points)
    (events : ∀ᶠ t in levels, ScheduleAt p.events t (painted t I K) (painted t J G))
    (isolated : Isolation p) (siteFrame : SpineBack.SiteFrame p w.ids)
    (rows : ∀ qs rs H, Joined p qs rs H →
      ∃ h y g placed tab scale, Partition p H h f ∧ Repair d I J K G q u u' p y g ∧
        Placement g placed y.all.toFinset tab ∧ Mask placed (w.clean h) (schedule y) ∧
        (∀ v ∈ y.all, OwnerSlots y v (tab v)) ∧ Origins.Exact y tab ∧
        HitIndex y tab ∧ HitBalance.Complete y tab ∧
        SpineBack.Transfer side old y tab w I J K G prior detached threadedHeap p.frame (w.clean h) ∧
        w.routes (p.hull.heap (values d J G u') (delivered I J q) h) ∧
        SpineBack.Locality y w I J G L p scale ∧
        Nonempty (SpineBack.SpineFees I J L old y workFront workTP (p.units qs rs) scale) ∧
        ∀ᶠ t in levels, Renewal p old y (painted t I K) (painted t J G) t) :
    SpineBack.Correspondence d r I K side q L J G flip u u' k workFront workTP p f w where
  toStages := stages
  edit := edit
  old := old
  prior := prior
  detached := detached
  threadedHeap := threadedHeap
  logic := logic
  price := price
  root := root
  dir := dir
  events := events
  isolated := isolated
  siteFrame := siteFrame
  rows := rows

end DCH.Unified.Merger.PhysMergerFinal.CoreClosure
