module

public import DCH.Merger.PayloadAccounting
import Mathlib.Tactic

/-! The actual suspended geometry of a payload-based refinement, and a
certificate for both the slab separation and the stored color history. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray Overlay
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "C" => PointCertificate S T H

def StoredBand.Valid : StoredBand S T H → Prop
  | .normal p q s => SliceRows p.point q.point s.rows ∧ p.Ordered q ∧
      s.rows.Realizes (fun v => v.test p.redExit q.blueExit) s.old ∧ ∀ i, ¬s.old.Uncolored i
  | .inverted _ _ => True

theorem PayloadRun.certificate {w : EdgeWindows S U} {p q : End} {s bands work}
    (run : PayloadRun w p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1) :
    Band.Tiles p.point.1 q.point.1 (bands.map StoredBand.band) ∧
    ∀ b ∈ bands, b.Valid ∧ b.band.Sound U := by
  induction run with
  | zero same => exact ⟨same,by simp⟩
  | suspend f a ord rows =>
    have gap := SiteEnd.covered_gap _ _ ord (rows.search_covered f.bits a.covered)
    refine ⟨⟨rfl,ord.1,rfl⟩,?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨⟨rows,ord,f.bits,a.covered⟩,gap,fun _ hx => model.normal_polarity gap.some hx⟩
  | select f a c eq l r _ _ il ir =>
    have ⟨tl,sl⟩ := il (model.restrict le_rfl r.1.le)
    have ⟨tr,sr⟩ := ir (model.restrict l.1.le le_rfl)
    exact ⟨List.map_append .. ▸ tl.append tr,fun b hb => (List.mem_append.mp hb).elim (sl b) (sr b)⟩
  | invert f a e g hit _ _ il ir =>
    have mid := hit.left.2.trans hit.right.1
    have ⟨tl,sl⟩ := il (model.restrict le_rfl (mid.trans_le hit.right.2).le)
    have ⟨tr,sr⟩ := ir (model.restrict (hit.left.1.trans_lt mid).le le_rfl)
    refine ⟨?_,?_⟩
    · rw [List.map_append,List.map_cons]
      exact tl.append ⟨rfl,mid,tr⟩
    · intro b hb
      rcases List.mem_append.mp hb with h|h
      · exact sl _ h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨trivial,hit.polarity⟩
      · exact sr _ h

theorem PayloadRun.tiling {w : EdgeWindows S U} {p q : End} {s bs work} (run : PayloadRun w p q s bs work)
    (model : RoofSite S T U H p.point.1 q.point.1) :
    SiteBand.Tiling U p.point.1 q.point.1 ((bs.map StoredBand.band).map SiteBand.ordinary) := by
  obtain ⟨tile,geom⟩ := run.certificate model
  apply SiteBand.Tiling.fromPhase tile
  rintro b hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  exact (geom _ hz).2

theorem SiteEnd.covers {p q : End} (c : C) (domain : c.origin.1 ∈ Icc p.point.1 q.point.1)
    (col : siteRed p.redExit ⟨c.origin,c.rays⟩ ∨ siteBlue q.blueExit ⟨c.origin,c.rays⟩) :
    ∃ d ∈ p.names++q.names, (c.interval ∩ d.interval).Nonempty := by
  rcases col with ⟨x,hx,test⟩|⟨y,hy,test⟩
  · cases p with
    | equality => simp [redExit] at hx
    | selected a =>
      obtain rfl := Option.some.inj hx
      have overlap := (rightTest_iff a c).mp test
      have bound := a.origin_mem.1.trans (domain.1.trans c.origin_mem.2)
      exact ⟨a,by simp [names],max c.left.1 a.left.1,
        ⟨le_max_left ..,max_le (c.origin_mem.1.trans c.origin_mem.2) bound⟩,
        ⟨le_max_right ..,max_le overlap (a.origin_mem.1.trans a.origin_mem.2)⟩⟩
  · cases q with
    | equality => simp [blueExit] at hy
    | selected b =>
      obtain rfl := Option.some.inj hy
      have overlap := (leftTest_iff c b).mp test
      have bound := c.origin_mem.1.trans (domain.2.trans b.origin_mem.2)
      exact ⟨b,by simp [names],max c.left.1 b.left.1,
        ⟨le_max_left ..,max_le (c.origin_mem.1.trans c.origin_mem.2) overlap⟩,
        ⟨le_max_right ..,max_le bound (b.origin_mem.1.trans b.origin_mem.2)⟩⟩

theorem PayloadRun.covered {w : EdgeWindows S U} {p q : End} {s bands work}
    (run : PayloadRun w p q s bands work) (model : RoofSite S T U H p.point.1 q.point.1)
    (width : p.point.1 < q.point.1) (c : C) (domain : c.origin.1 ∈ Icc p.point.1 q.point.1) :
    ∃ d ∈ bands.flatMap StoredBand.names, (c.interval ∩ d.interval).Nonempty := by
  obtain ⟨tile,geom⟩ := run.certificate model
  obtain ⟨b,mem,range⟩ := tile.covers width domain
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨valid,sound⟩ := geom _ hz
  cases z with
  | normal a b st =>
    obtain ⟨rows,_,bits,cov⟩ := valid
    obtain ⟨d,hd,meet⟩ := SiteEnd.covers c range (rows.search_covered bits cov ⟨c.origin,c.rays⟩ range)
    exact ⟨d,List.mem_flatMap.mpr ⟨_,hz,hd⟩,meet⟩
  | inverted e f =>
    have lo := lt_of_le_of_ne range.1 (e.no_vertex c.rays.vertex).symm
    have hi := lt_of_le_of_ne range.2 (f.no_vertex c.rays.vertex)
    have inv := sound _ ⟨lo,hi⟩
    have inside := c.inside
    rw [←model.clipped] at inside
    exact (inv.not_ge ((RoofSite.vertex_height c.rays.vertex).symm.le.trans (interior_iff_roof.mp inside).2.le)).elim

end DCH.Merger
