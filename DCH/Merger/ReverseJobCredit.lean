module

public import DCH.Merger.ReverseJobCounts
import Mathlib.Tactic

/-! The same buffer used for reverse ray shooting pays for walking that interval during Create Shortcuts. Joining consecutive read intervals counts their common boundary once. -/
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

variable {cur : Cursor (UpperChain (discretize S K)) x}

theorem columns {z w : ℝ} {a : AlignedArray (UpperChain (discretize S K)) z w}
    (read : ArrayRead cur z w a time) (inside : x∈Icc z w) :
    openColumns D z w≤time := by
  obtain ⟨_,_,_,_,_,rfl⟩ := read
  let b := cur.collect z w
  obtain ⟨P,Q,eq,_,_,low,high,_⟩ := cur.collect_spec inside (upperChain_increasing R)
  let test := fun p : Point => decide (p.1∈Ioo z w)
  have left : P.countP test=0 := List.countP_eq_zero.mpr
    (fun p m h => (of_decide_eq_true h).1.not_ge (low p m))
  have right : Q.countP test=0 := List.countP_eq_zero.mpr
    (fun p m h => (high p m).asymm (of_decide_eq_true h).2)
  have small : openColumns D z w≤b.middle.length := by
    change List.countP test D≤b.middle.length
    rw [eq,List.countP_append,List.countP_append,left,right,Nat.zero_add,Nat.add_zero]
    exact List.countP_le_length
  have extra := b.middle_le
  change _≤b.work+4*b.points.length+_
  omega

theorem site_columns {arr : AlignedArray (UpperChain (discretize S K)) p.point.1 q.point.1}
    (read : ReadSite cur p q arr time) (inside : x∈Icc p.point.1 q.point.1) :
    openColumns D p.point.1 q.point.1≤time := by
  obtain ⟨a,b,c,array,_,_,rfl⟩ := read
  have := columns array inside
  omega

def portion (s : HeldSites tab p q) :=
  openColumns D p.point.1 q.point.1+s.entries.length+4

theorem portion_append (s : HeldSites tab p q) (t : HeldSites tab q r) :
    portion (s.append t)≤portion s+portion t := by
  have sz := scan_two (S:=S) (K:=K) (m:=q.point.1) (le_refl p.point.1) (le_refl r.point.1)
  have := open_le_closed D p.point.1 r.point.1
  unfold portion
  rw [entries_append]
  omega

theorem anchor {a b : SiteEnd V S K} {cell : HeldCell source a b}
    (action : AnchorRead v d cur cell s time) (inside : x∈Icc p.point.1 q.point.1) :
    portion s≤time := by
  obtain ⟨_,_,_,read,job,rfl⟩ := action
  have := processed job
  have := site_columns read inside
  unfold portion
  omega

theorem extend {rows : Slice (SiteInput V)} {col : ℝ}
    (action : ExtendRead v d rows col cur s time) (inside : x∈Icc p.point.1 q.point.1) :
    portion s≤time := by
  obtain ⟨_,_,_,_,read,job,saved,rfl⟩ := action
  have := ordinary job
  have := site_columns read inside
  rw [portion,kept saved]
  omega

theorem join {i j : PointCertificate V S K} {u z : PointCertificate T S K}
    {a b : EdgeEquality V S K} {left : Archived source (.selected i) (.equality a)}
    {right : Archived source (.equality b) (.selected j)}
    {ready : HeldSites tab (.selected u) (.selected z)}
    (action : JoinRead v left right cur ready time) (inside : x∈Icc u.origin.1 z.origin.1) :
    portion ready≤time := by
  obtain ⟨_,_,_,_,_,read,job,rfl⟩ := action
  have := joined job
  have := site_columns read inside
  unfold portion
  omega

theorem segment {l r : Point} {rows : Slice (SiteInput T)}
    {finger : Cursor (UpperChain (discretize S K)) l.1} {b : HeldSegment S K tab}
    (action : RefineSegment tab l r rows finger b time) :
    portion b.cells≤time := by
  obtain ⟨low,_,_,_,_,_,read,job,saved,rfl⟩ := action
  have pos : l.1∈Icc b.a.point.1 b.b.point.1 := by rw [←low]; exact ⟨le_rfl,b.cells.order⟩
  have := columns read pos
  have := ordinary job
  rw [portion,kept saved]
  simp only [SiteEnd.point]
  omega

end ReverseJobs

end DCH.Merger
