module

public import DCH.Merger.ReverseJobSlice
import Mathlib.Tactic

/-! Read a reverse interval from the active scan, starting at its incident finger. Narrowing and allocation are included here. The job itself charges collection, guard lookups and installation. -/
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

open MarkerRead (Row narrow)

def prepare {L : List Point} {x : ℝ} (cur : Cursor L x) (lo hi : ℝ) (src : List Row) :
    TimeM ℕ Job := do
  TimeM.tick (18*src.length+24)
  let rows ← narrow lo hi src
  pure ⟨lo,hi,cur.collect lo hi,rows⟩

structure Entry (block : HeldSegment S K tab) where
  first : End
  last : End
  cells : HeldSites tab first last
  slice : SectionOf block cells
  at_ : ℝ
  cur : Cursor D at_
  pos : at_∈Icc first.toRight.1 last.toLeft.1

variable {block : HeldSegment S K tab}

def Entry.make (e : Entry block) :=
  prepare e.cur e.first.toRight.1 e.last.toLeft.1 e.cells.scanRows

theorem Entry.range (e : Entry block) :
    block.a.point.1≤e.make.ret.lo ∧ e.make.ret.lo≤e.make.ret.hi ∧ e.make.ret.hi≤block.b.point.1 :=
  ⟨e.slice.bounds.1,e.pos.1.trans e.pos.2,e.slice.bounds.2⟩

theorem Entry.valid (e : Entry block)
    (mem : endMarks block.cells.ends⊆E)
    (full : ∀p∈E,p.1∈Ioo block.a.point.1 block.b.point.1 → p∈endMarks block.cells.ends) :
    e.make.ret.Valid T S K E Z := by
  have width := e.pos.1.trans e.pos.2
  obtain ⟨crop,head,tail⟩ := trim e.cells width
  have front := (e.cells.schedule (Z:=Z))
  have middle := crop.schedule front
  refine ⟨⟨e.at_,e.cur,e.pos,rfl⟩,_,_,middle,e.cells.scan_reads.narrowed _ _,
    ⟨e.first.toRight,Finset.mem_filter.mpr ⟨head,le_rfl,width⟩,rfl⟩,
    ⟨e.last.toLeft,Finset.mem_filter.mpr ⟨tail,width,le_rfl⟩,rfl⟩,?_,?_⟩
  · exact fun _ m => mem (e.slice.names.1 (Finset.mem_filter.mp m).1)
  · intro p hp ix
    exact Finset.mem_filter.mpr ⟨e.slice.names.2 p
      (full _ hp (Ioo_subset_Ioo e.slice.bounds.1 e.slice.bounds.2 ix)) ix,Ioo_subset_Icc_self ix⟩

theorem Entry.cost (e : Entry block) :
    e.make.time+e.make.ret.cost D+9≤800*portion e.cells := by
  let a := e.first.toRight.1
  let b := e.last.toLeft.1
  let rows := e.cells.scanRows
  have fewer : openColumns D a b≤openColumns D e.first.point.1 e.last.point.1 := by
    apply List.countP_mono_left
    simp only [decide_eq_true_eq]
    exact fun _ _ m => Ioo_subset_Ioo (owner_before false e.first) (neg_le_neg_iff.mp (owner_before true e.last)) m
  obtain ⟨eq,time⟩ := MarkerRead.narrow_run a b rows
  have len : (narrow a b rows).ret.length≤rows.length := by rw [eq];exact MarkerRead.crop_length ..
  have count : rows.length=e.cells.entries.length+1 := e.cells.scan_size
  simp only [make,prepare,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_pure,Job.cost]
  change 18*rows.length+24+((narrow a b rows).time+0)+
    (794*openColumns D a b+290*(narrow a b rows).ret.length+2230)+9≤_
  unfold portion
  omega

def total (chain : List Point) (jobs : List Job) (setup : ℕ) := setup+visits chain jobs

end ReverseJobs

end DCH.Merger
