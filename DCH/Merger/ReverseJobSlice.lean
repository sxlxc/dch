module

public import DCH.Merger.ReverseJobCredit
import Mathlib.Tactic

/-! The changed part of a reverse band starts and ends at facing exits. Discard the two outward half-rows while leaving the rest of the streak linked. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReverseJobs

variable {V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V} {tab : CandidateTable T}
  {p q r : SiteEnd T S K} {s : HeldSites tab p q} {n t time : ℕ} {x : ℝ}
  {v : SpliceView} {d : Bool}
local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "U" => PointCertificate T S K
local notation "Inv" => StoredBand T S K
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

theorem end_union (s : HeldSites tab p q) (t : HeldSites tab q r) :
    (s.append t).ends=s.ends∪t.ends := by
  induction s with
  | done z => simp [HeldSites.append,HeldSites.ends,t.first_end]
  | step _ _ ih => simp [HeldSites.append,HeldSites.ends,ih,Finset.insert_union]

theorem concat {u : SiteEnd T S K} (s : HeldSites tab p q) (t : HeldSites tab q r) (u' : HeldSites tab r u) :
    (s.append t).append u'=s.append (t.append u') := by
  induction s with
  | done => rfl
  | step c _ ih => exact congrArg (HeldSites.step c) (ih t)

theorem stop (s : HeldSites tab p q) : s.append (.done _)=s := by
  induction s with
  | done => rfl
  | step c _ ih => exact congrArg (HeldSites.step c) ih

theorem order_exits (s : HeldSites tab p q) (h : p.point.1<q.point.1) :
    p.toRight.1≤q.toLeft.1 := by
  have mem := (s.in_entries q).mp s.last_end
  have ne : q≠p := fun eq => h.ne (congrArg (fun z : End => z.point.1) eq.symm)
  exact p.exits_ordered q ((List.pairwise_cons.mp s.sorted_entries).1 q ((List.mem_cons.mp mem).resolve_left ne))

def SectionOf (b : Block) (s : HeldSites tab p q) : Prop :=
  ∃(front : HeldSites tab (.equality b.a) p) (back : HeldSites tab q (.equality b.b)),
    b.cells=front.append (s.append back)

variable {block : HeldSegment S K tab}

theorem SectionOf.bounds (inc : SectionOf block s) :
    block.a.point.1≤p.toRight.1 ∧ q.toLeft.1≤block.b.point.1 := by
  obtain ⟨front,back,_⟩ := inc
  exact ⟨front.order.trans (owner_before false p),(neg_le_neg_iff.mp (owner_before true q)).trans back.order⟩

theorem SectionOf.names (inc : SectionOf block s) :
    endMarks s.ends⊆endMarks block.cells.ends ∧
    ∀z∈endMarks block.cells.ends,z.1∈Ioo p.toRight.1 q.toLeft.1 → z∈endMarks s.ends := by
  obtain ⟨front,back,eq⟩ := inc
  rw [eq,end_union,end_union,endMarks_union,endMarks_union]
  refine ⟨Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right,?_⟩
  intro z hz pos
  rcases Finset.mem_union.mp hz with left|rest
  · exact (pos.1.not_ge (((front.schedule (Z:=∅)).bounded _ left).2)).elim
  exact (Finset.mem_union.mp rest).resolve_right fun right =>
    pos.2.not_ge (((back.schedule (Z:=∅)).bounded _ right).1)

theorem trim (s : HeldSites tab p q) (width : p.toRight.1≤q.toLeft.1) :
    MarkerSchedule.Trim p.toLeft.1 q.toRight.1 p.toRight.1 q.toLeft.1 s.markerGaps ∧
    p.toRight∈endMarks s.ends ∧ q.toLeft∈endMarks s.ends := by
  have l : p.toRight∈endMarks s.ends := Finset.mem_biUnion.mpr ⟨p,s.first_end,p.exit_mem.2⟩
  have r : q.toLeft∈endMarks s.ends := Finset.mem_biUnion.mpr ⟨q,s.last_end,q.exit_mem.1⟩
  have schedule := s.schedule (Z:=∅)
  exact ⟨⟨(schedule.bounded _ l).1,width,(schedule.bounded _ r).2,
    fun _ m => schedule.clear _ m _ l,fun _ m => schedule.clear _ m _ r⟩,l,r⟩

end ReverseJobs

end DCH.Merger
