module

public import DCH.Merger.InitialStored
public import DCH.Merger.RestoreCells
import Mathlib.Tactic

/-! Read a seeded cell as a restartable archive cell. An uncolored row
would supply a certificate disjoint from every chosen one. This proof
also works for an open cell adjoining a proper crossing. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical

namespace Seeding
variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {p q b : SiteEnd S T G} {Q : Finset (PointCertificate S T G)}
local notation "P" => SiteEnd S T G
local notation "C" => PointCertificate S T G
local notation "X" => EdgeEquality S T G

private theorem right_le {a b : C} (le : a.origin.1≤b.origin.1) : a.right.1≤b.right.1 := by
  rcases le.eq_or_lt with same|lt
  · have eq : a=b := SiteEnd.selected.inj
      (SiteEnd.column_injective (a₁:=.selected a) (a₂:=.selected b) same)
    exact eq ▸ le_rfl
  · exact a.right_exit_mono b lt

private theorem left_le {a b : C} (le : a.origin.1≤b.origin.1) : a.left.1≤b.left.1 := by
  rcases le.eq_or_lt with same|lt
  · have eq : a=b := SiteEnd.selected.inj
      (SiteEnd.column_injective (a₁:=.selected a) (a₂:=.selected b) same)
    exact eq ▸ le_rfl
  · exact a.left_exit_mono b lt

theorem covered (maximal : PointCertificate.Maximal Q) (inside : p.Inside q)
    (consecutive : p.Consecutive Q q) {s : Slice (SiteInput S)} (rows : SliceRows p.point q.point s)
    {colors : ProtectedColoring s.size} (bits : s.Realizes (fun v => v.test p.redExit q.blueExit) colors) :
    ∀ i, ¬colors.Uncolored i := by
  intro i bad
  have real := bad.real
  cases i with
  | zero => omega
  | succ i =>
    have hi : i<s.size := by omega
    let v := s.get i hi
    have mem : v∈s.items := by dsimp only [v]; rw [←s.atIndex]; apply List.getElem_mem
    let query : PayloadQuery (.fresh s) p q := ⟨colors,bits,Slice.all_shrinks colors⟩
    have free : ¬siteRed p.redExit v ∧ ¬siteBlue q.blueExit v := query.uncolored i hi bad
    have range := p.pivot_interior q v (rows.contained _ mem) free.1 free.2
    obtain ⟨c,eq⟩ := PointCertificate.exists_at v.ray.vertex (inside _ v.ray.vertex (Ioo_subset_Icc_self range))
    have dirs := c.rays.directions_congr v.ray eq
    obtain ⟨a,ma,x,cx,ax⟩ := maximal.2 c
    rcases consecutive a ma with before|after
    · cases p with
      | equality e =>
        have lt := lt_of_le_of_ne before (e.no_vertex a.rays.vertex)
        exact Set.disjoint_left.mp (a.separated_by_equality c e.inner e.facing lt
          ((congrArg Prod.fst eq).symm ▸ range.1)) ax cx
      | selected l =>
        have hit := (rightTest_iff l c).mpr (cx.1.trans (ax.2.trans (right_le (a:=a) (b:=l) before)))
        exact free.1 ⟨_,rfl,by simpa only [rightShadowTest,dirs.1,eq] using hit⟩
    · cases q with
      | equality e =>
        have lt := lt_of_le_of_ne after (e.no_vertex a.rays.vertex).symm
        exact Set.disjoint_left.mp (c.separated_by_equality a e.inner e.facing
          ((congrArg Prod.fst eq).symm ▸ range.2) lt) cx ax
      | selected r =>
        have hit := (leftTest_iff c r).mpr ((left_le (a:=r) (b:=a) after).trans (ax.1.trans cx.2))
        exact free.2 ⟨_,rfl,by simpa only [leftShadowTest,dirs.2,eq] using hit⟩

theorem cell (maximal : PointCertificate.Maximal Q) (inside : p.Inside q)
    (next : p.Consecutive Q q) (width : p.point.1<q.point.1)
    (c : StoredCell p q) (framed : c.Framed table) :
    ∃a : Archived table p q, a.cell=c := by
  cases c with
  | suspended p q s rows sep bits =>
    exact ⟨⟨s,⟨rows,⟨width,sep⟩,bits,covered maximal inside next rows bits⟩,framed⟩,rfl⟩
  | opened p q s rows edge _ =>
    obtain ⟨color,bits⟩ := rows.colors (p:=p) (q:=q)
    let saved : PayloadState S := ⟨s,color,State.start color⟩
    have order : p.Ordered q := by
      refine ⟨width,?_⟩
      cases p <;> cases q <;> first | trivial | simp [Updated.OldEquality] at edge
    refine ⟨⟨saved,⟨rows,order,bits,covered maximal inside next rows bits⟩,framed⟩,?_⟩
    cases p <;> cases q <;> first | rfl | simp [Updated.OldEquality] at edge

end Seeding

end DCH.Merger
