module

public import DCH.Merger.EndStreak
public import DCH.Merger.StaticState
import Mathlib.Tactic

/-! Two forward passes create shortcuts on all ordered ordinary outer
streaks of one polarity. Each selected record and each input vertex is
consumed once, including inputs skipped between two streaks. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay MarkerGap
open scoped Classical

abbrev ColumnBand := ℝ × ℝ

def selectBands : List ColumnBand → List Selected → List ColumnBand × ℕ
  | [], _ => ([],0)
  | (l,r)::B, V =>
    let pre := readWhile (fun (v : Selected) => decide (v.origin.1 ≤ l)) V
    let keep := readWhile (fun (v : Selected) => decide (v.origin.1 < r)) pre.rest
    let out := gapColumns l r keep.taken
    let tail := selectBands B keep.rest
    (out ++ tail.1,pre.visits+keep.visits+3*keep.taken.length+2+tail.2)

/-- Includes the emitted gap cells and the list traversal for their concatenation. -/
theorem selectBands_cost (B : List ColumnBand) (V : List Selected) :
    (selectBands B V).2 ≤ 4*V.length+4*B.length ∧
      (selectBands B V).1.length ≤ 2*V.length+B.length := by
  induction B generalizing V with
  | nil => simp [selectBands]
  | cons b B ih =>
    rcases b with ⟨l,r⟩
    let pre := readWhile (fun (v : Selected) => decide (v.origin.1 ≤ l)) V
    let keep := readWhile (fun (v : Selected) => decide (v.origin.1 < r)) pre.rest
    have hp : pre.taken.length+pre.rest.length=V.length ∧ pre.visits=pre.taken.length+1 :=
      readWhile_cost ..
    have hk : keep.taken.length+keep.rest.length=pre.rest.length ∧ keep.visits=keep.taken.length+1 :=
      readWhile_cost ..
    have tail := ih keep.rest
    change pre.visits+keep.visits+3*keep.taken.length+2+(selectBands B keep.rest).2 ≤ _ ∧
      (gapColumns l r keep.taken ++ (selectBands B keep.rest).1).length ≤ _
    rw [List.length_append,gapColumns_length,List.length_cons]
    omega

def inBand (b : ColumnBand) (v : Selected) := decide (b.1 < v.origin.1 ∧ v.origin.1 < b.2)

theorem selectBands_eq (B : List ColumnBand) (V : List Selected)
    (ordered : B.Pairwise (fun p q => p.2 ≤ q.1)) (width : ∀ b ∈ B, b.1 ≤ b.2)
    (sorted : V.Pairwise (fun p q => p.origin.1 < q.origin.1)) :
    (selectBands B V).1 = B.flatMap fun b => gapColumns b.1 b.2 (V.filter (inBand b)) := by
  induction B generalizing V with
  | nil => rfl
  | cons b B ih =>
    rcases b with ⟨l,r⟩
    let pre := readWhile (fun (v : Selected) => decide (v.origin.1 ≤ l)) V
    let keep := readWhile (fun (v : Selected) => decide (v.origin.1 < r)) pre.rest
    have hp : pre.rest = V.filter (fun v => !decide (v.origin.1 ≤ l)) :=
      (readWhile_spec _ V sorted (by simp; grind)).2
    have sl : pre.rest.Pairwise (fun p q => p.origin.1 < q.origin.1) := hp ▸ sorted.filter _
    have hk := readWhile_spec (fun (v : Selected) => decide (v.origin.1 < r)) pre.rest sl (by simp; grind)
    change keep.taken = _ ∧ keep.rest = _ at hk
    have kept : keep.taken = V.filter (inBand (l,r)) := by
      rw [hk.1,hp,List.filter_filter]
      apply List.filter_congr
      intro v _
      simp [inBand]
      grind
    have ll : l ≤ r := width _ List.mem_cons_self
    have next (b : ColumnBand) (hb : b ∈ B) : keep.rest.filter (inBand b) = V.filter (inBand b) := by
      rw [hk.2,hp,List.filter_filter,List.filter_filter]
      apply List.filter_congr
      intro v _
      have le : r ≤ b.1 := (List.pairwise_cons.mp ordered).1 b hb
      simp [inBand]
      grind
    have tail := ih keep.rest (List.pairwise_cons.mp ordered).2 (fun b hb => width _ (.tail _ hb))
      (hk.2 ▸ sl.filter _)
    change gapColumns l r keep.taken ++ (selectBands B keep.rest).1 = _ ++ _
    rw [kept,tail]
    congr 1
    apply List.flatMap_congr
    exact fun b hb => congrArg (gapColumns b.1 b.2) (next b hb)

def sweepShortcuts (B : List ColumnBand) (V : List Selected) (outer : List Point) : List Shortcut × ℕ :=
  let gaps := selectBands B V
  let cuts := scan gaps.1 outer
  (cuts.1,gaps.2+cuts.2)

theorem sweepShortcuts_cost (B : List ColumnBand) (V : List Selected) (outer : List Point) :
    (sweepShortcuts B V outer).2 ≤ 10*V.length+7*B.length+2*outer.length := by
  have := selectBands_cost B V
  have := scan_linear (selectBands B V).1 outer
  change (selectBands B V).2+(scan (selectBands B V).1 outer).2 ≤ _
  omega

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "G" => MarkerGap S T H

/-- A pair of actual crossing records certifies one interval. -/
def Ordinary (b : ColumnBand) : Prop :=
  ∃ a z : EdgeEquality S T H, b = (a.point.1,z.point.1) ∧ a.point.1 < z.point.1 ∧
    (SiteEnd.equality a).Inside (.equality z)

theorem collect_gaps (B : List ColumnBand) (f : ColumnBand → List ColumnBand)
    (ordered : B.Pairwise (fun p q => p.2 ≤ q.1))
    (single : ∀ b ∈ B, ColumnTiling b.1 b.2 (f b) ∧
      ∃ gs : List G, gs.map (fun m => (m.lo.1,m.hi.1)) = f b) :
    (B.flatMap f).Pairwise (fun p q => p.2 ≤ q.1) ∧
    (∀ m ∈ B.flatMap f, m.1 ≤ m.2) ∧
    ∃ gs : List G, gs.map (fun m => (m.lo.1,m.hi.1)) = B.flatMap f := by
  induction B with
  | nil => exact ⟨.nil,by simp,[],rfl⟩
  | cons b B ih =>
    obtain ⟨tile,g,hg⟩ := single _ List.mem_cons_self
    obtain ⟨ord,wd,gs,hgs⟩ := ih (List.pairwise_cons.mp ordered).2 (fun b hb => single b (.tail _ hb))
    refine ⟨List.pairwise_append.mpr ⟨tile.ordered,ord,?_⟩,?_,g++gs,by simp [hg,hgs]⟩
    · intro x hx y hy
      obtain ⟨c,hc,hy⟩ := List.mem_flatMap.mp hy
      exact (tile.member hx).2.2.trans (((List.pairwise_cons.mp ordered).1 c hc).trans
        (((single _ (.tail _ hc)).1).member hy).1)
    · intro m hm
      rcases List.mem_append.mp hm with hl | hr
      · exact (tile.member hl).2.1
      · exact wd m hr

theorem sweepShortcuts_correct (B : List ColumnBand) (Q : List C) (maximal : PointCertificate.Maximal Q.toFinset)
    (sorted : Q.Pairwise (fun p q => p.origin.1 < q.origin.1))
    (ordered : B.Pairwise (fun p q => p.2 ≤ q.1)) (bands : ∀ b ∈ B, Ordinary (S:=S) (T:=T) (H:=H) b) :
    let V := Q.map Selected.ofCertificate
    let out := sweepShortcuts B V (UpperChain T)
    ∃ gs : List G, out.1.toFinset = family gs.toFinset ∧
      gs.map (fun m => (m.lo.1,m.hi.1)) = (selectBands B V).1 ∧
      gs.Pairwise (fun m n => m.hi.1 ≤ n.lo.1) ∧
      out.2 ≤ 10*Q.length+7*B.length+2*(UpperChain T).length := by
  let V := Q.map Selected.ofCertificate
  have vord : V.Pairwise (fun p q => p.origin.1 < q.origin.1) := List.pairwise_map.mpr sorted
  have width (b : ColumnBand) (hb : b ∈ B) : b.1 ≤ b.2 := by
    obtain ⟨a,z,rfl,lt,_⟩ := bands b hb
    exact lt.le
  let f := fun b : ColumnBand => gapColumns b.1 b.2 (V.filter (inBand b))
  have eq : (selectBands B V).1 = B.flatMap f := selectBands_eq _ _ ordered width vord
  obtain ⟨ord,wd,gs,map⟩ := collect_gaps (S:=S) (T:=T) (H:=H) B f ordered (by
    intro b hb
    obtain ⟨a,z,rfl,lt,inside⟩ := bands b hb
    obtain ⟨tile,⟨gs,map,_⟩,_⟩ := scan_streak maximal sorted a z lt inside
    exact ⟨tile,gs,map⟩)
  have gOrd := List.pairwise_map.mp (map ▸ ord)
  have h := scan_correct gs gOrd (fun m hm => wd _ (map ▸ List.mem_map_of_mem hm))
  rw [map,←eq] at h
  exact ⟨gs,h.1,map.trans eq.symm,gOrd,by simpa [V] using sweepShortcuts_cost B V (UpperChain T)⟩

end DCH.Merger
