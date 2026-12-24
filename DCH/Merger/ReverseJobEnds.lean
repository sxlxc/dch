module

public import DCH.Merger.ReverseJobWing
public import DCH.Merger.ReestablishReverseRange
import Mathlib.Tactic

/-! The old opening records which shield may have changed. The outward endpoint of the job is the matching exit at the next old site. -/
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

variable {read : GuardAccess} {low high hit : Point} {was : List (HeldSegment S K source)}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {l r' : Point} {f g : EdgeEquality S T H} {m k : HeldSegment S K source}
  {i j : PointCertificate V S K} {h z : PointCertificate T S K}
  {left right : EdgeEquality V S K} {e e' : EdgeEquality T S K}

def LeftLimit (m : Prior) (x : ℝ) : Prop :=
  ∃(i : C) (a : Old) (b : End), i.origin.1<m.b.point.1 ∧
    (∀c : C,SiteEnd.selected c∈m.cells.ends → c.origin.1≤ i.origin.1) ∧
    a.Ordered (.selected i) ∧ b.point=a.point ∧ x=b.toRight.1 ∧ m.a.point.1≤ i.origin.1 ∧
    ∃ (t : HeldSites source (.equality m.a) a) (c : HeldCell source a (.selected i))
      (arc : Archived source (.selected i) (.equality m.b)),
      m.cells=(t.append (.step c (.done _))).append (.step (.payload arc) (.done _))

def RightLimit (m : Prior) (x : ℝ) : Prop :=
  ∃(i : C) (a : Old) (b : End), m.a.point.1< i.origin.1 ∧
    (∀c : C,SiteEnd.selected c∈m.cells.ends → i.origin.1≤c.origin.1) ∧
    (SiteEnd.selected i).Ordered a ∧ b.point=a.point ∧ x=b.toLeft.1 ∧ i.origin.1≤m.b.point.1 ∧
    ∃ (c : HeldCell source (.selected i) a) (t : HeldSites source a (.equality m.b))
      (arc : Archived source (.equality m.a) (.selected i)),
      m.cells=.step (.payload arc) (.step c t)

theorem left_limit {head : HeldSites source (.equality m.a) (.selected i)}
    {old : Archived source (.selected i) (.equality m.b)}
    (piece : m.cells.LastOpen head old) {a : Old} {b : End}
    (order : a.Ordered (.selected i)) (eq : b.point=a.point)
    (end_ : ∃ (t : HeldSites source (.equality m.a) a) (c : HeldCell source a (.selected i)),
      head=t.append (.step c (.done _))) :
    LeftLimit (T:=T) m b.toRight.1 := by
  refine ⟨i,a,b,old.valid.2.1.1,?_,order,eq,rfl,head.order,?_⟩
  case refine_2 =>
    obtain ⟨arc,eq,_⟩ := piece
    obtain ⟨t,c,same⟩ := end_
    exact ⟨t,c,arc,by rw [eq,same]⟩
  obtain ⟨_,same,_⟩ := piece
  intro c mem
  rw [same,end_union] at mem
  rcases Finset.mem_union.mp mem with old|new
  · exact (head.record_range _ old).2
  · simp only [HeldSites.ends,Finset.mem_insert,SiteEnd.selected.injEq,Finset.mem_singleton,
      reduceCtorEq,or_false] at new
    exact (congrArg (fun z : C => z.origin.1) new).le

theorem right_limit {tail : HeldSites source (.selected i) (.equality m.b)}
    {old : Archived source (.equality m.a) (.selected i)}
    (piece : m.cells.FirstOpen tail old) {a : Old} {b : End}
    (order : (SiteEnd.selected i).Ordered a) (eq : b.point=a.point)
    (end_ : ∃ (c : HeldCell source (.selected i) a) (t : HeldSites source a (.equality m.b)),
      tail=.step c t) :
    RightLimit (T:=T) m b.toLeft.1 := by
  refine ⟨i,a,b,old.valid.2.1.1,?_,order,eq,rfl,tail.order,?_⟩
  case refine_2 =>
    obtain ⟨arc,eq,_⟩ := piece
    obtain ⟨c,t,same⟩ := end_
    exact ⟨c,t,arc,by rw [eq,same]⟩
  obtain ⟨_,same,_⟩ := piece
  intro c mem
  rw [same,HeldSites.ends] at mem
  exact (tail.record_range _ ((Finset.mem_insert.mp mem).resolve_left (by simp))).1

theorem before_shield {a : Old} {b : End} (s : HeldSites tab b (.selected h))
    (eq : b.point=a.point) (ord : a.Ordered (.selected i)) (same : h.origin=i.origin) :
    b.toRight.1≤ i.origin.1 := by
  have width : b.point.1<h.origin.1 := by rw [same,eq];exact ord.1
  exact (order_exits s width).trans (h.origin_mem.1.trans_eq (congrArg Prod.fst same))

theorem after_shield {a : Old} {b : End} (s : HeldSites tab (.selected h) b)
    (eq : b.point=a.point) (ord : (SiteEnd.selected i).Ordered a) (same : h.origin=i.origin) :
    i.origin.1≤b.toLeft.1 := by
  have width : h.origin.1<b.point.1 := by rw [same,eq];exact ord.1
  exact (congrArg Prod.fst same.symm).trans_le (h.origin_mem.2.trans (order_exits s width))

end ReverseJobs

end DCH.Merger
