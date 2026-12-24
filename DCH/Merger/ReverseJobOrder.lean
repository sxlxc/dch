module

public import DCH.Merger.ReverseJobBuild
import Mathlib.Tactic

/-! Read the reverse calls in their published order. Each new band covers exactly its own global marker columns in its strict interior. -/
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

variable {table : CandidateTable S} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {block : HeldSegment S K tab}
  {blocks : List (HeldSegment S K tab)} {js : List Job}

def OrderedBlocks (blocks : List Block) :=
  blocks.Pairwise (fun a b => a.b.point.1≤b.a.point.1)

structure InBand (E : Finset Point) (block : Block) : Prop where
  mem : endMarks block.cells.ends⊆E
  full : ∀p∈E,p.1∈Ioo block.a.point.1 block.b.point.1 → p∈endMarks block.cells.ends

theorem blocks_layout (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands) :
    OrderedBlocks rev.blocks ∧
      ∀b∈rev.blocks,b.a.point.1∈Icc u.point.1 w.point.1 ∧ b.b.point.1∈Icc u.point.1 w.point.1 ∧
      InBand (endMarks rev.ends) b := by
  induction ss with
  | done => cases rev; simp [OrderedBlocks,Opposite.blocks]
  | @step i j k cell tail ih =>
    cases cell with
    | forward p q ar sound width =>
      cases rev with
      | forward _ _ more =>
        obtain ⟨sorted,layout⟩ := ih more
        refine ⟨sorted,?_⟩
        intro b mb
        obtain ⟨left,right,ok⟩ := layout b mb
        exact ⟨Icc_subset_Icc_left width.le left,Icc_subset_Icc_left width.le right,ok⟩
    | reverse e f width neg =>
      cases rev with
      | reverse _ _ a b low high cells more =>
        obtain ⟨sorted,layout⟩ := ih more
        have first := congrArg Prod.fst low
        have last := congrArg Prod.fst high
        have bound := (tail.reverse_schedule more).bounded
        have stp : f.point.1≤k.point.1 := tail.order
        have hd := (cells.schedule (Z:=∅)).bounded
        simp only [Opposite.blocks,Opposite.ends,cells.full_names,endMarks_union,OrderedBlocks,List.pairwise_cons]
        refine ⟨⟨fun g m => last.trans_le (layout _ m).1.1,sorted⟩,?_⟩
        intro g mg
        rcases List.mem_cons.mp mg with eq|mg
        · subst g
          refine ⟨⟨first.ge,first.trans_le (width.le.trans stp)⟩,
            ⟨width.le.trans_eq last.symm,last.trans_le stp⟩,Finset.subset_union_left,?_⟩
          intro z m pos
          exact (Finset.mem_union.mp m).resolve_right fun h =>
            pos.2.not_ge (last.trans_le (bound _ h).1)
        obtain ⟨left,right,ok⟩ := layout _ mg
        refine ⟨Icc_subset_Icc_left width.le left,Icc_subset_Icc_left width.le right,
          ok.mem.trans Finset.subset_union_right,?_⟩
        intro z m pos
        refine ok.full z ((Finset.mem_union.mp m).resolve_left ?_) pos
        exact fun h => pos.1.not_ge (((hd _ h).2.trans_eq last).trans left.1)

inductive Queue {S T : Finset Point} {K : Finset Shortcut} {tab : CandidateTable T} :
    List (HeldSegment S K tab) → List Job → ℕ → Prop
  | nil : Queue [] [] 0
  | cons {b bs js n} (e : Entry b) (more : Queue bs js n) :
    Queue (b::bs) (e.make.ret::js) (e.make.time+n)

theorem Queue.append {bs : List Block} {ys : List Job} (front : Queue blocks js t)
    (tail : Queue bs ys n) : Queue (blocks++bs) (js++ys) (t+n) := by
  induction front with
  | nil => simpa only [List.nil_append,Nat.zero_add]
  | cons e more ih =>
    rw [List.cons_append,List.cons_append,Nat.add_assoc]
    exact .cons e ih

theorem Queue.evidence (jobs : Queue blocks js t) {j : Job} (mj : j∈js) :
    ∃b∈blocks,∃e : Entry b,e.make.ret=j := by
  induction jobs with
  | nil => cases mj
  | cons e more ih =>
    rcases List.mem_cons.mp mj with eq|m
    · exact ⟨_,List.mem_cons_self,e,eq.symm⟩
    obtain ⟨b,mb,f,eq⟩ := ih m
    exact ⟨b,List.mem_cons_of_mem _ mb,f,eq⟩

theorem Queue.ordered (jobs : Queue blocks js t) (order : OrderedBlocks blocks) : OrderedJobs js := by
  induction jobs with
  | nil => exact List.Pairwise.nil
  | cons e more ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
    refine List.pairwise_cons.mpr ⟨?_,ih rest⟩
    intro j mj
    obtain ⟨b,mb,f,rfl⟩ := more.evidence mj
    exact e.range.2.2.trans ((before _ mb).trans f.range.1)

theorem Queue.valid (jobs : Queue blocks js t) (sub : blocks <:+: rev.blocks) :
    OrderedJobs js ∧ ∀j∈js,j.Valid T S K (fields rev.selections rev.crossings) Z := by
  obtain ⟨ordered,layout⟩ := blocks_layout ss rev
  refine ⟨jobs.ordered (ordered.sublist sub.sublist),?_⟩
  intro j m
  obtain ⟨b,mb,e,rfl⟩ := jobs.evidence m
  have ok := (layout b (sub.sublist.subset mb)).2.2
  rw [←rev.marker_fields]
  exact e.valid ok.mem ok.full

end ReverseJobs

end DCH.Merger
