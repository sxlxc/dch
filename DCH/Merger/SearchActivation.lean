module

public import DCH.Merger.SearchJoin
public import DCH.Merger.ReestablishReverseSaved
public import DCH.Merger.ReestablishHeldCore
import Mathlib.Tactic

/-! Use the same slice after a role change. Only the descriptor of an
accessed cell has to be interpreted. All comparisons are inherited. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter Historical
open scoped Classical

variable {S T : Finset Point} {K : Finset Shortcut} {tab : CandidateTable T}
local notation "End" => SiteEnd T S K
local notation "C" => PointCertificate T S K
local notation "Row" => SiteInput T

namespace GapState
variable {p q : PointCertificate T S K} {read : ℝ→SiteInput T} (s : GapState read p q)
  {full : Slice (SiteInput T)} (keys : s.keys=full.items.map (fun u => u.p.1))

include keys in
theorem same_size : full.size=s.keys.length := by simp [keys]

def activate (sep : p.right.1<q.left.1) (full : Slice Row)
    (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame tab p.origin q.origin full)
    (keys : s.keys=full.items.map (fun u => u.p.1)) :
    Archived tab (.selected p) (.selected q) := by
  let c := searchCast (same_size s keys) s.splitter.colors (cursorOf s.splitter)
  let saved : PayloadState T := ⟨full,c.1,c.2⟩
  refine ⟨saved,⟨rows,⟨p.origin_mem.2.trans_lt (sep.trans_le q.origin_mem.1),sep⟩,?_⟩,frame⟩
  obtain ⟨tests,clear,_⟩ := searchCast_spec (same_size s keys) s.splitter.colors (cursorOf s.splitter)
  refine ⟨?_,fun i h => s.covered i ((clear i).mp h)⟩
  intro i hi
  change i < full.size at hi
  have mem : full.get i hi ∈ full.items := by rw [←full.atIndex]; apply List.getElem_mem
  have lim : i<s.keys.length := hi.trans_eq (same_size s keys)
  have key : s.keys[i]=(full.get i hi).p.1 := by
    simp only [keys,List.getElem_map,full.atIndex i hi]
  have point : (read s.keys[i]).p=(full.get i hi).p := by
    rw [key]
    exact s.rows.lookup (full.get i hi).ray.vertex (rows.contained _ mem)
  have dirs := (read s.keys[i]).ray.directions_congr (full.get i hi).ray point
  change (full.get i hi).test (some p.right) (some q.left)=c.1.inspect (i+1)
  rw [tests,s.colors i lim,SiteInput.test_eq]
  simp only [siteRed,siteBlue,Option.mem_def,Option.some.injEq,exists_eq_left',
    rightShadowTest,leftShadowTest,dirs.1,dirs.2,point]

theorem activation_energy (sep : p.right.1<q.left.1) (full : Slice Row)
    (rows : SliceRows p.origin q.origin full) (frame : CandidateFrame tab p.origin q.origin full)
    (keys : s.keys=full.items.map (fun u => u.p.1)) :
    (s.activate sep full rows frame keys).cell.energy ≤
      joinedAnswerCredit (.pause s.splitter)+4*full.size+4 := by
  have size := same_size s keys
  have saved := (searchCast_spec size s.splitter.colors (cursorOf s.splitter)).2.2
  change sliceCredit full-searchSpent (searchCast size s.splitter.colors (cursorOf s.splitter)).2.moves ≤ _
  rw [saved]
  have credit := cursor_credit s.splitter
  rw [←congrArg SplitArray.potential size] at credit
  unfold sliceCredit Slice.credit
  omega

end GapState

def HeldCell.active {p q : End} : HeldCell tab p q → Archived tab p q
  | .payload arc => arc
  | .joined _ _ _ state sep full rows frame keys => state.activate sep full rows frame keys

theorem HeldCell.active_energy {p q : End} (c : HeldCell tab p q) :
    c.active.cell.energy ≤ c.energy := by
  cases c with
  | payload => exact le_rfl
  | joined p q read state sep full rows frame keys => exact state.activation_energy sep full rows frame keys

end DCH.Merger
