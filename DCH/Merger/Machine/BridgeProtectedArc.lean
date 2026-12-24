module

public import DCH.Merger.Machine.BridgeProtectedRun

/-! Transfer the protected-window conclusions to actual point coordinates
on the clipped source threads. If the facing tip avoids the strict arc,
a movement inside proves both saved endpoints occur on this very view. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable
open scoped Classical

theorem Origin.left_overshoot {S T a b L R e} (origin : Origin e S T a b (savedLookups S T a b L R))
    {src dst : Point} (source : src∈upperVertices S) (dest : dst∈upperVertices S)
    (pair : (src,dst)∈savedPairs L) (sep : GeometricallySeparated (savedPairs L))
    (avoid : a.1∉Ioo dst.1 src.1) {i : ℕ} (moved : (false,i)∈e.result.departures)
    (inside : (e.A.node i).point.1∈Ioo dst.1 src.1) : (e.A.node i).point.1 < e.finish.1.1 ∧ e.finish.1.1 < src.1 := by
  obtain ⟨⟨p,rfl⟩,_,_⟩ := origin
  let j := savedLookups S T a b L R
  let e := p.execution j
  let C := chainL S a
  have hi : i<C.length := (e.result_spec.2.initial _ moved).2.trans_le p.valid.2.2.1
  have hg : p.gi<C.length := p.valid.2.1.2.trans_le p.valid.2.2.1
  have position := (chainL_member hi).2
  change (C.node i).point.1∈Ioo dst.1 src.1 at inside
  have tip : src.1≤a.1 := le_of_not_gt (fun early => avoid ⟨inside.1.trans_le position,early⟩)
  obtain ⟨u,hu,atU⟩ := chainL_contains source tip
  obtain ⟨v,hv,atV⟩ := chainL_contains dest ((inside.1.trans inside.2).le.trans tip)
  have key : (u,v)∈restrictPairs C (savedPairs L) := (mem_restrictPairs C).mpr ⟨hu,hv,by simpa only [C,atU,atV] using pair⟩
  have span : v < i ∧ i < u :=
    ⟨(C.ordered _ hv _ hi).mpr (by simpa only [C,atV] using inside.1),
      (C.ordered _ hi _ hu).mpr (by simpa only [C,atU] using inside.2)⟩
  have result : i < p.gi ∧ p.gi < u :=
    p.facing_entry j false rfl (separated_restriction C sep) key hu hv (span.1.trans span.2) moved span
  have l := (C.ordered _ hi _ hg).mp result.1
  have r := (C.ordered _ hg _ hu).mp result.2
  change (C.node i).point.1 < (C.node p.gi).point.1 ∧ (C.node p.gi).point.1 < src.1
  exact ⟨l,by simpa only [C,atU] using r⟩

theorem Origin.left_far {S T a b L R e} (origin : Origin e S T a b (savedLookups S T a b L R))
    {src dst : Point} (source : src∈upperVertices S) (dest : dst∈upperVertices S)
    (pair : (src,dst)∈savedPairs L) (sep : GeometricallySeparated (savedPairs L))
    (avoid : a.1∉Ioo src.1 dst.1) (goal : dst.1 ≤ e.finish.1.1) {i : ℕ} (moved : (false,i)∈e.result.departures)
    (inside : (e.A.node i).point.1∈Ioo src.1 dst.1) : False := by
  obtain ⟨⟨p,rfl⟩,_,_⟩ := origin
  let j := savedLookups S T a b L R
  let e := p.execution j
  let C := chainL S a
  have hi : i<C.length := (e.result_spec.2.initial _ moved).2.trans_le p.valid.2.2.1
  have hg : p.gi<C.length := p.valid.2.1.2.trans_le p.valid.2.2.1
  have position := (chainL_member hi).2
  change (C.node i).point.1∈Ioo src.1 dst.1 at inside
  have tip : dst.1≤a.1 := le_of_not_gt (fun early => avoid ⟨inside.1.trans_le position,early⟩)
  obtain ⟨u,hu,atU⟩ := chainL_contains source ((inside.1.trans inside.2).le.trans tip)
  obtain ⟨v,hv,atV⟩ := chainL_contains dest tip
  have key : (u,v)∈restrictPairs C (savedPairs L) := (mem_restrictPairs C).mpr ⟨hu,hv,by simpa only [C,atU,atV] using pair⟩
  have span : u < i ∧ i < v :=
    ⟨(C.ordered _ hu _ hi).mpr (by simpa only [C,atU] using inside.1),
      (C.ordered _ hi _ hv).mpr (by simpa only [C,atV] using inside.2)⟩
  change dst.1 ≤ (C.node p.gi).point.1 at goal
  have target : v ≤ p.gi := le_of_not_gt (fun bad => by
    have badCol := (C.ordered _ hg _ hv).mp bad
    apply goal.not_gt
    simpa only [C,atV] using badCol)
  have away : v ≤ i := p.far_side j false rfl (separated_restriction C sep) key hv (span.1.trans span.2) target moved
  omega

theorem Origin.right_overshoot {S T a b L R e} (origin : Origin e S T a b (savedLookups S T a b L R))
    {src dst : Point} (source : src∈upperVertices T) (dest : dst∈upperVertices T)
    (pair : (src,dst)∈savedPairs R) (sep : GeometricallySeparated (savedPairs R))
    (avoid : b.1∉Ioo src.1 dst.1) {i : ℕ} (moved : (true,i)∈e.result.departures)
    (inside : (e.B.node i).point.1∈Ioo src.1 dst.1) : src.1 < e.finish.2.1 ∧ e.finish.2.1 < (e.B.node i).point.1 := by
  obtain ⟨⟨p,rfl⟩,_,_⟩ := origin
  let j := savedLookups S T a b L R
  let e := p.execution j
  let C := chainR T b
  have hi : i<C.length := (e.result_spec.2.initial _ moved).2.trans_le p.valid.2.2.2.2.2
  have hg : p.gj<C.length := p.valid.2.2.2.2.1.2.trans_le p.valid.2.2.2.2.2
  have position := (chainR_member hi).2
  change (C.node i).point.1∈Ioo src.1 dst.1 at inside
  have tip : b.1≤src.1 := le_of_not_gt (fun past => avoid ⟨past,position.trans_lt inside.2⟩)
  obtain ⟨u,hu,atU⟩ := chainR_contains source tip
  obtain ⟨v,hv,atV⟩ := chainR_contains dest (tip.trans (inside.1.trans inside.2).le)
  have key : (u,v)∈restrictPairs C (savedPairs R) := (mem_restrictPairs C).mpr ⟨hu,hv,by simpa only [C,atU,atV] using pair⟩
  have span : u < i ∧ i < v :=
    ⟨(C.ordered _ hu _ hi).mpr (by simpa only [C,atU] using inside.1),
      (C.ordered _ hi _ hv).mpr (by simpa only [C,atV] using inside.2)⟩
  have result : u < p.gj ∧ p.gj < i :=
    p.facing_entry j true rfl (separated_restriction C sep) key hu hv (span.1.trans span.2) moved span
  have l := (C.ordered _ hu _ hg).mp result.1
  have r := (C.ordered _ hg _ hi).mp result.2
  change src.1 < (C.node p.gj).point.1 ∧ (C.node p.gj).point.1 < (C.node i).point.1
  exact ⟨by simpa only [C,atU] using l,r⟩

theorem Origin.right_far {S T a b L R e} (origin : Origin e S T a b (savedLookups S T a b L R))
    {src dst : Point} (source : src∈upperVertices T) (dest : dst∈upperVertices T)
    (pair : (src,dst)∈savedPairs R) (sep : GeometricallySeparated (savedPairs R))
    (avoid : b.1∉Ioo dst.1 src.1) (goal : e.finish.2.1 ≤ dst.1) {i : ℕ} (moved : (true,i)∈e.result.departures)
    (inside : (e.B.node i).point.1∈Ioo dst.1 src.1) : False := by
  obtain ⟨⟨p,rfl⟩,_,_⟩ := origin
  let j := savedLookups S T a b L R
  let e := p.execution j
  let C := chainR T b
  have hi : i<C.length := (e.result_spec.2.initial _ moved).2.trans_le p.valid.2.2.2.2.2
  have hg : p.gj<C.length := p.valid.2.2.2.2.1.2.trans_le p.valid.2.2.2.2.2
  have position := (chainR_member hi).2
  change (C.node i).point.1∈Ioo dst.1 src.1 at inside
  have tip : b.1≤dst.1 := le_of_not_gt (fun past => avoid ⟨past,position.trans_lt inside.2⟩)
  obtain ⟨u,hu,atU⟩ := chainR_contains source (tip.trans (inside.1.trans inside.2).le)
  obtain ⟨v,hv,atV⟩ := chainR_contains dest tip
  have key : (u,v)∈restrictPairs C (savedPairs R) := (mem_restrictPairs C).mpr ⟨hu,hv,by simpa only [C,atU,atV] using pair⟩
  have span : v < i ∧ i < u :=
    ⟨(C.ordered _ hv _ hi).mpr (by simpa only [C,atV] using inside.1),
      (C.ordered _ hi _ hu).mpr (by simpa only [C,atU] using inside.2)⟩
  change (C.node p.gj).point.1 ≤ dst.1 at goal
  have target : p.gj ≤ v := le_of_not_gt (fun bad => by
    have badCol := (C.ordered _ hv _ hg).mp bad
    apply goal.not_gt
    simpa only [C,atV] using badCol)
  have away : i ≤ v := p.far_side j true rfl (separated_restriction C sep) key hv (span.1.trans span.2) target moved
  omega

end DCH.Merger.Physical.BridgeCode
