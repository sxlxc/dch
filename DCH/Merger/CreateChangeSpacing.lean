module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateChangeRun
import Mathlib.Tactic

/-! Combine local shortcut coverage with the old spacing on untouched intervals. Shared endpoints prevent an unmarked interval from straddling two scans. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

open MarkerRead (Row Reads)
variable {edge current : Fields} {links : CutGuard → Links}

variable {j : Job} {p : CutPatch} {js : List Job} {v : List CutPatch × Fields}

theorem Job.Valid.ends (ok : j.Valid S T H E Z) :
    MarkedColumn E j.lo ∧ MarkedColumn E j.hi := by
  obtain ⟨_,_,_,_,⟨u,mu,eq⟩,⟨z,mz,last⟩,sub,_⟩ := ok.rows
  exact ⟨⟨_,sub mu,eq⟩,⟨_,sub mz,last⟩⟩

theorem Repaired.contacts (pass : Repaired S T H N E Z old js v) :
    ∀z∈E,z∈frontier (clippedRegion (upperClosure T) H) →
      z∈frontier (clippedRegion (upperClosure T) N) := by
  intro z m here
  by_cases off : OffJobs js z.1
  · exact ((pass.off _ off).contacts z rfl).mp here
  unfold OffJobs at off
  push Not at off
  obtain ⟨j,mj,hj⟩ := off
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,crop,built,stable⟩ := pass.each j mj
  exact ((stable _ (Ioo_subset_Icc_self hj)).contacts z rfl).mp (built.anchors z (crop z m hj) here)

theorem Repaired.spacing (pass : Repaired S T H N E Z old js v) (ok : ∀j∈js,j.Valid S T H E Z)
    (frame : SpliceView.SpacedOn T H E (Z ∩ {x | OffJobs js x})) :
    SpliceView.SpacedOn T N E Z := by
  intro u hu m hm y hy z hz e he um my yz ze zone left right
  by_contra miss
  have width := ((um.trans my).trans (yz.trans ze)).le
  have off : ∀x∈Icc u.1 e.1,OffJobs js x := by
    intro x pos j mj inside
    obtain ⟨⟨a,ma,lo⟩,⟨b,mb,hi⟩⟩ := (ok j mj).ends
    have before : j.lo<u.1 :=
      lt_of_not_ge fun early => miss ⟨a,ma,lo.symm ▸ early,lo.trans_le (inside.1.le.trans pos.2)⟩
    have later : e.1<j.hi :=
      lt_of_not_ge fun late => miss ⟨b,mb,(pos.1.trans inside.2.le).trans_eq hi.symm,hi.trans_le late⟩
    obtain ⟨_,_,_,_,_,_,_,_,w,plan,sub,_,built,stable⟩ := pass.each j mj
    have keep {f : Point} (ix : f.1∈Icc u.1 e.1) :=
      ((stable _ (Icc_subset_Icc before.le later.le ix)).vertices f rfl).mpr
    exact built.no_overlap w plan (keep ⟨le_rfl,width⟩ hu) (keep ⟨um.le,(my.trans (yz.trans ze)).le⟩ hm)
      (keep ⟨(um.trans my).le,(yz.trans ze).le⟩ hy) (keep ⟨((um.trans my).trans yz).le,ze.le⟩ hz)
      (keep ⟨width,le_rfl⟩ he) um my yz ze zone
      (fun ⟨f,mf,h⟩ => miss ⟨f,sub mf,h⟩) x pos inside
  have prev {f : Point} (ix : f.1∈Icc u.1 e.1) := ((pass.off _ (off _ ix)).vertices f rfl).mpr
  exact miss (frame u (prev ⟨le_rfl,width⟩ hu) m (prev ⟨um.le,(my.trans (yz.trans ze)).le⟩ hm)
    y (prev ⟨(um.trans my).le,(yz.trans ze).le⟩ hy) z (prev ⟨((um.trans my).trans yz).le,ze.le⟩ hz)
    e (prev ⟨width,le_rfl⟩ he) um my yz ze (fun x ix => ⟨zone ix,off x ix⟩) left right)

end CreateShortcuts

end DCH.Merger
