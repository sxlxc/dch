module

public import DCH.Merger.StreakPartition
public import DCH.Merger.MarkerScan
public import DCH.Merger.SelectedState
import Mathlib.Tactic

/-! The shortcut loop takes the recorded origin/exit triples in order. It
builds two gaps per selected record and one terminal gap, including the
case of a trivial streak. Geometric witnesses are used in its proof only. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

/-- The first stream contains the selected origins for a single streak. -/
def gapColumns (lo hi : ℝ) : List Selected → List (ℝ × ℝ)
  | [] => [(lo,hi)]
  | s::ss => (lo,s.left.1)::(s.left.1,s.right.1)::gapColumns s.right.1 hi ss

/-- Both coordinates of the ray intersections are read from the selected record. -/
def gapPairs (lo hi : Point) : List Selected → List (Point × Point)
  | [] => [(lo,hi)]
  | s::ss => (lo,s.left)::(s.left,s.right)::gapPairs s.right hi ss

theorem gapPairs_columns (lo hi : Point) (ss : List Selected) :
    (gapPairs lo hi ss).map (fun g => (g.1.1,g.2.1))=gapColumns lo.1 hi.1 ss := by
  induction ss generalizing lo with
  | nil => rfl
  | cons s ss ih => simp [gapPairs,gapColumns,ih]

theorem gapColumns_length (lo hi : ℝ) (ss : List Selected) : (gapColumns lo hi ss).length = 2*ss.length+1 := by
  induction ss generalizing lo with
  | nil => rfl
  | cons s ss ih => simp [gapColumns,ih]; omega

/-- Consecutive closed intervals meet exactly at their common column.
Zero-width point certificates and repeated event columns are allowed. -/
inductive ColumnTiling : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | nil (x) : ColumnTiling x x []
  | cons {x y z rest} : x ≤ y → ColumnTiling y z rest → ColumnTiling x z ((x,y)::rest)

namespace ColumnTiling
theorem range {x y G} (t : ColumnTiling x y G) : x ≤ y := by induction t <;> grind

theorem member {x y G} (t : ColumnTiling x y G) {u : ℝ × ℝ} (mem : u ∈ G) :
    x ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ y := by
  induction t with
  | nil => contradiction
  | cons le tail ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨le_rfl,le,tail.range⟩
    · obtain ⟨lo,wd,hi⟩ := ih hm
      exact ⟨le.trans lo,wd,hi⟩

theorem ordered {x y G} (t : ColumnTiling x y G) : G.Pairwise (fun p q => p.2 ≤ q.1) := by
  induction t with
  | nil => exact .nil
  | cons _ tail ih => exact List.pairwise_cons.mpr ⟨fun _ hm => (tail.member hm).1,ih⟩

theorem locate {x y G} (t : ColumnTiling x y G) {u : ℝ} (lo : x ≤ u) (hi : u < y) :
    ∃ g ∈ G, g.1 ≤ u ∧ u < g.2 := by
  induction t with
  | nil => exact (hi.not_ge lo).elim
  | @cons x z y rest le tail ih =>
    rcases lt_or_ge u z with lt | ge
    · exact ⟨(x,z),by simp,lo,lt⟩
    · obtain ⟨g,hm,h⟩ := ih ge hi
      exact ⟨g,.tail _ hm,h⟩

end ColumnTiling

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "End" => SiteEnd S T H
local notation "B" => clippedRegion (upperClosure T) H

theorem sorted_origins {cs : List C} (h : cs.Pairwise (fun a b => a.right.1 < b.left.1)) :
    cs.Pairwise (fun a b => a.origin.1 < b.origin.1) :=
  h.imp (fun {a b} lt => a.origin_mem.2.trans_lt (lt.trans_le b.origin_mem.1))

private theorem ordered_ends {Q : Finset C} (maximal : PointCertificate.Maximal Q) {a b : End}
    (lt : a.point.1 < b.point.1) (ha : ∀ c, a = .selected c → c ∈ Q)
    (hb : ∀ c, b = .selected c → c ∈ Q) : a.Ordered b := by
  refine ⟨lt,?_⟩
  cases a with
  | equality => trivial
  | selected p =>
    cases b with
    | equality => trivial
    | selected q => exact MarkerGap.ordered_exits maximal (ha p rfl) (hb q rfl) lt

/-- Equality boundary witnesses and maximality reconstruct the whole
ordered family needed by the joint outer-chain scan. The implementation
reads only the two endpoints and the already computed selected records. -/
theorem certify_gapPairs {Q : Finset C} (maximal : PointCertificate.Maximal Q) (a b : End)
    (lt : a.point.1 < b.point.1) (inside : a.Inside b)
    (ha : ∀ c, a = .selected c → c ∈ Q) (hb : ∀ c, b = .selected c → c ∈ Q)
    (cs : List C) (sorted : cs.Pairwise (fun p q => p.origin.1 < q.origin.1))
    (exactly : ∀ c, c ∈ cs ↔ c ∈ Q ∧ a.point.1 < c.origin.1 ∧ c.origin.1 < b.point.1) :
    let cols := gapColumns a.toRight.1 b.toLeft.1 (cs.map Selected.ofCertificate)
    ColumnTiling a.toRight.1 b.toLeft.1 cols ∧
      ∃ G : List (MarkerGap S T H), G.map (fun m => (m.lo,m.hi)) = gapPairs a.toRight b.toLeft (cs.map Selected.ofCertificate) := by
  induction cs generalizing a with
  | nil =>
    have adj : SiteEnd.Consecutive Q a b := by
      intro c hc
      by_contra! h
      exact List.not_mem_nil ((exactly c).mpr ⟨hc,h.1,h.2⟩)
    have ord := ordered_ends maximal lt ha hb
    obtain ⟨w⟩ := SiteEnd.gap_witness maximal a b ord inside adj ha hb
    exact ⟨.cons (SiteEnd.gap_order a b ord) (.nil _),[⟨_,_,w⟩],rfl⟩
  | cons c cs ih =>
    obtain ⟨cq,ac,cb⟩ := (exactly c).mp List.mem_cons_self
    have cv : ∀ d, (SiteEnd.selected c : End) = .selected d → d ∈ Q := fun d eq => SiteEnd.selected.inj eq ▸ cq
    have adj : SiteEnd.Consecutive Q a (.selected c) := by
      intro d hd
      by_contra! h
      have mem := (exactly d).mpr ⟨hd,h.1,h.2.trans cb⟩
      rcases List.mem_cons.mp mem with rfl | dm
      · exact h.2.false
      · exact (List.pairwise_cons.mp sorted).1 d dm |>.not_gt h.2
    have localInside : a.Inside (.selected c) :=
      fun v hv hx => inside v hv ⟨hx.1,hx.2.trans cb.le⟩
    have ord := ordered_ends maximal ac ha cv
    obtain ⟨gap⟩ := SiteEnd.gap_witness maximal a (.selected c) ord localInside adj ha cv
    have next (d : C) : d ∈ cs ↔ d ∈ Q ∧ c.origin.1 < d.origin.1 ∧ d.origin.1 < b.point.1 := by
      constructor
      · intro dm
        have ⟨qd,_,db⟩ := (exactly d).mp (.tail _ dm)
        exact ⟨qd,(List.pairwise_cons.mp sorted).1 d dm,db⟩
      · rintro ⟨qd,cd,db⟩
        exact (List.mem_cons.mp ((exactly d).mpr ⟨qd,ac.trans cd,db⟩)).resolve_left
          (fun e => cd.ne (congrArg (fun s : C => s.origin.1) e.symm))
    obtain ⟨tile,G,he⟩ := ih (.selected c) cb (fun v hv hx => inside v hv ⟨ac.le.trans hx.1,hx.2⟩) cv
      (List.pairwise_cons.mp sorted).2 next
    refine ⟨.cons (SiteEnd.gap_order a (.selected c) ord)
      (.cons (c.origin_mem.1.trans c.origin_mem.2) tile),⟨_,_,gap⟩::⟨_,_,.point c⟩::G,?_⟩
    simp only [List.map_cons,he,gapPairs,Selected.ofCertificate,SiteEnd.toRight,SiteEnd.toLeft]

theorem certify_gapColumns {Q : Finset C} (maximal : PointCertificate.Maximal Q) (a b : End)
    (lt : a.point.1 < b.point.1) (inside : a.Inside b)
    (ha : ∀ c, a = .selected c → c ∈ Q) (hb : ∀ c, b = .selected c → c ∈ Q)
    (cs : List C) (sorted : cs.Pairwise (fun p q => p.origin.1 < q.origin.1))
    (exactly : ∀ c, c ∈ cs ↔ c ∈ Q ∧ a.point.1 < c.origin.1 ∧ c.origin.1 < b.point.1) :
    let cols := gapColumns a.toRight.1 b.toLeft.1 (cs.map Selected.ofCertificate)
    ColumnTiling a.toRight.1 b.toLeft.1 cols ∧
      ∃ G : List (MarkerGap S T H), G.map (fun m => (m.lo.1,m.hi.1)) = cols := by
  obtain ⟨tile,G,e⟩ := certify_gapPairs maximal a b lt inside ha hb cs sorted exactly
  refine ⟨tile,G,?_⟩
  simpa [List.map_map,Function.comp_def,gapPairs_columns] using congrArg (List.map (fun g : Point×Point => (g.1.1,g.2.1))) e

/-- An actual invocation of the numerical marker scan, after extracting
the contiguous selections delimited by its two equality records. -/
theorem scan_streak {Q : List C} (maximal : PointCertificate.Maximal Q.toFinset)
    (sorted : Q.Pairwise (fun p q => p.origin.1 < q.origin.1)) (a b : EdgeEquality S T H)
    (order : a.point.1 < b.point.1) (inside : (SiteEnd.equality a).Inside (.equality b)) :
    let records := (Q.map Selected.ofCertificate).filter (fun s => a.point.1 < s.origin.1 ∧ s.origin.1 < b.point.1)
    let cols := gapColumns a.point.1 b.point.1 records
    let out := MarkerGap.scan cols (UpperChain T)
    ColumnTiling a.point.1 b.point.1 cols ∧
    (∃ G : List (MarkerGap S T H), G.map (fun m => (m.lo.1,m.hi.1)) = cols ∧
      out.1.toFinset = MarkerGap.family G.toFinset) ∧
    out.2 ≤ 2*(UpperChain T).length+3*(2*records.length+1) := by
  let cs := Q.filter (fun c => a.point.1 < c.origin.1 ∧ c.origin.1 < b.point.1)
  obtain ⟨tile,G,eq⟩ := certify_gapColumns maximal (.equality a) (.equality b) order inside
    (by simp) (by simp) cs (sorted.filter _) (by intro c; simp [cs,SiteEnd.point])
  have recEq : cs.map Selected.ofCertificate = (Q.map Selected.ofCertificate).filter
      (fun s => a.point.1 < s.origin.1 ∧ s.origin.1 < b.point.1) := by
    rw [List.filter_map]
    congr 1
  have mapEq := eq
  rw [recEq] at tile mapEq
  have cert := MarkerGap.scan_correct G (List.pairwise_map.mp (mapEq ▸ tile.ordered))
    (fun m hm => by
      have := tile.member (mapEq ▸ List.mem_map_of_mem (f := fun j : MarkerGap S T H => (j.lo.1,j.hi.1)) hm)
      exact this.2.1)
  rw [mapEq] at cert
  refine ⟨tile,⟨G,mapEq,cert.1⟩,?_⟩
  exact cert.2.trans_eq (by rw [← List.length_map (f := fun j : MarkerGap S T H => (j.lo.1,j.hi.1)),mapEq,gapColumns_length])

end DCH.Merger
