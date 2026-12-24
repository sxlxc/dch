module

public import DCH.Merger.ReestablishConsumedSelections
public import DCH.Merger.ReverseJobInherited
public import DCH.Merger.ExchangeGeometry
import Mathlib.Tactic

/-! Only one cell of the opposite archive can lie between the two
crossings of a reversed band consumed by the current call. Its interior
contains neither a second crossing nor a surviving selected vertex. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex OracleArray TreeSplitter Reestablish
open scoped Classical

variable {S V T : Finset Point} {H K : Finset Shortcut} {table : CandidateTable S}
  {source : CandidateTable V} {i j u w : SiteEnd S V H} {hist : Sites table u w}
  {part : hist.Local i j} {prior : Opposite (K:=K) source hist.bands}
  {v : SpliceView} {l r : Point}

theorem FringeInput.unselected (fr : FringeInput part prior v l r T)
    (shown : v.old∈upperVertices (S∪V : Finset Point))
    (mid : Opposite (K:=K) source part.live.bands) (c : PointCertificate V S K) :
    .selected c∉mid.ends :=
  fun m => (part.consumed_selection fr.edit fr.left fr.right fr.first fr.last mid c m).2
    (ReverseJobs.live_origin fr shown c)

theorem _root_.DCH.Merger.HeldSites.single {a b : SiteEnd V S K} (cells : HeldSites source a b)
    (width : a.point.1<b.point.1)
    (clear : ∀z∈cells.ends, z.point.1∉Ioo a.point.1 b.point.1) :
    ∃cell : HeldCell source a b, cells=.step cell (.done _) := by
  cases cells with
  | done => exact width.false.elim
  | @step a c b first rest =>
    have no := clear c (Finset.mem_insert_of_mem rest.first_end)
    cases rest with
    | done => exact ⟨first,rfl⟩
    | step next tail => exact (no ⟨first.order.1,next.order.1.trans_le tail.order⟩).elim

theorem _root_.DCH.Merger.HeldSites.reversed_single {a b : EdgeEquality V S K} {e f : EdgeEquality S V H}
    (cells : HeldSites source (.equality a) (.equality b))
    (geo : Exchange.Geometry S V H K)
    (low : a.point=e.point) (high : b.point=f.point)
    (width : e.point.1<f.point.1) (neg : Ioo e.point.1 f.point.1 ⊆ reverseZone S V H)
    (free : ∀c : PointCertificate V S K, .selected c∉cells.ends) :
    ∃cell : HeldCell source (.equality a) (.equality b), cells=.step cell (.done _) := by
  apply cells.single (by change a.point.1<b.point.1; rwa [low,high])
  intro z mem pos
  cases z with
  | selected c => exact free c mem
  | equality c =>
    let g : Exchange.Geometry V S K H :=
      ⟨by rw [Finset.union_comm]; exact geo.gp,geo.dis.symm,geo.back,geo.front⟩
    change c.point.1∈Ioo a.point.1 b.point.1 at pos
    obtain ⟨x,same⟩ := g.cross low.symm high.symm c (Ioo_subset_Icc_self pos)
    rw [low,high,←same] at pos
    have m := g.model e f a b low.symm high.symm
    exact (show roof (UpperChain (discretize V H)) x.point.1<roof (UpperChain S) x.point.1 from neg pos).ne
      ((m.frontier_height x.facing (Ioo_subset_Icc_self pos)).symm.trans x.height)

end DCH.Merger.Historical
