module

public import DCH.Merger.ReestablishAnchorCharge
import Mathlib.Tactic

/-! Identify the two representations of an old protected gap. The comparison
proofs on the row slice follow from the stored splitter oracle and its
complete key range. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter OracleArray
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut}
local notation "C" => PointCertificate V S K

/-- An extensional row certificate used for geometric facts about an existing
three-block gap. Its initial numeric cursor carries no previous moves. -/
theorem gap_archive {p q : C} {read : ℝ→SiteInput V} (state : GapState read p q) (sep : p.right.1<q.left.1)
    {tab : CandidateTable V} (full : Slice (SiteInput V)) (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame tab p.origin q.origin full) :
    ∃ arc : Archived tab (.selected p) (.selected q), arc.saved.rows=full ∧ arc.saved.state=State.start arc.saved.old ∧ arc.cell.energy=sliceCredit full := by
  obtain ⟨color,bits⟩ := rows.colors (p:=.selected p) (q:=.selected q)
  let payload : PayloadState V := ⟨full,color,State.start color⟩
  have all (i : ℕ) (bad : color.Uncolored i) : False := by
    obtain ⟨pos,lim⟩ := bad.real
    cases i with
    | zero => omega
    | succ i =>
      have hi : i<full.size := by omega
      let row := full.get i hi
      have m : row∈full.items := by dsimp only [row]; rw [←full.atIndex]; apply List.getElem_mem
      have where_ := rows.contained row m
      obtain ⟨j,hj,here⟩ := List.mem_iff_getElem.mp (state.rows.complete row.p row.ray.vertex where_)
      have point : (read state.keys[j]).p=row.p := here ▸ state.rows.lookup row.ray.vertex where_
      have dirs := (read state.keys[j]).ray.directions_congr row.ray point
      have no := mt (state.colors.uncolored j hj).mpr (state.covered (j+1))
      let query : PayloadQuery (.fresh full) (.selected p) (.selected q) := ⟨color,bits,Slice.all_shrinks color⟩
      have free := query.uncolored i hi bad
      change ¬siteRed (some p.right) row ∧ ¬siteBlue (some q.left) row at free
      apply no
      simpa only [siteRed,siteBlue,Option.mem_def,Option.some.injEq,exists_eq_left',rightShadowTest,leftShadowTest,dirs.1,dirs.2,point] using free
  have ord : (SiteEnd.selected p).Ordered (.selected q) := ⟨p.origin_mem.2.trans_lt (sep.trans_le q.origin_mem.1),sep⟩
  let arc : Archived tab (.selected p) (.selected q) := ⟨payload,⟨rows,ord,bits,all⟩,frame⟩
  exact ⟨arc,rfl,rfl,Nat.sub_zero _⟩

end DCH.Merger.Historical
