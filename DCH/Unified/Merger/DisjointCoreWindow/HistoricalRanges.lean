module
public import DCH.Merger.InitialBraces
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open DCH.Merger Set Overlay Historical GuardIndex Seeding
open scoped Classical

open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

variable {ps : List (HeldSegment T G table)} {qs : List (HeldSegment S K other)}
  {i : EdgeEquality S T G} {j : EdgeEquality T S K}

structure Ranges (ps : List (HeldSegment T G table)) (l h : ℝ) : Prop where
  sorted : (ps.map columns).Pairwise (fun a b => a.2≤b.1)
  exact_ : ∀u v,(u,v)∈ps.map columns ↔
    (u,v)∈realBands (UpperChain S) (UpperChain T) ∧ l≤u ∧ v≤h

theorem ranges (geo : Geometry S T G K) (range : ∀ k : X,k.point.1∈Icc l h)
    (match_ : ps.map columns=realBands (UpperChain S) (UpperChain T)) :
    Ranges ps l h := by
  refine ⟨match_ ▸ realBands_order geo.gp geo.dis,?_⟩
  intro a b
  constructor
  · intro m
    obtain ⟨r,_,eq⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨match_ ▸ m,(range r.a).1,(range r.b).2⟩
  · exact fun q => match_.symm ▸ q.1

theorem Ranges.done (p : Ranges ps l l) (geo : Geometry S T G K) : ps=[] := by
  cases ps with
  | nil => rfl
  | cons b bs =>
    obtain ⟨mem,u,v⟩ := (p.exact_ b.a.point.1 b.b.point.1).mp List.mem_cons_self
    exact ((below_of_band geo mem).1.not_ge (v.trans u)).elim

theorem Ranges.take (p : Ranges ps e.point.1 h) (lt : e.point.1< i.point.1)
    (le : i.point.1≤h) (mem : (e.point.1,i.point.1)∈realBands (UpperChain S) (UpperChain T)) :
    ∃ (r : HeldSites table (.equality e) (.equality i)) (tail : List (HeldSegment T G table)),
      ps=⟨e,i,r⟩::tail ∧ Ranges tail i.point.1 h := by
  have head := (p.exact_ _ _).mpr ⟨mem,le_rfl,le⟩
  cases ps with
  | nil => cases head
  | cons b bs =>
    obtain ⟨all_,ordered⟩ := List.pairwise_cons.mp p.sorted
    obtain ⟨bm,el,_⟩ := (p.exact_ b.a.point.1 b.b.point.1).mp List.mem_cons_self
    have width : b.a.point.1<b.b.point.1 := by
      obtain ⟨_,_,_,lt,_,at_⟩ := mem_realBands.mp bm
      obtain ⟨u,v⟩ := Prod.mk.inj at_
      rwa [u,v]
    rcases List.mem_cons.mp head with eq|later
    · obtain ⟨u,v⟩ := Prod.mk.inj eq
      rcases b with ⟨a,b,r⟩
      have same : e=a := SiteEnd.equality.inj
        (SiteEnd.column_injective (a₁:=.equality e) (a₂:=.equality a) u)
      have eq' : i=b := SiteEnd.equality.inj
        (SiteEnd.column_injective (a₁:=.equality i) (a₂:=.equality b) v)
      subst a b
      refine ⟨r,bs,rfl,ordered,?_⟩
      intro a b
      constructor
      · intro m
        obtain ⟨at_,_,hi⟩ := (p.exact_ a b).mp (.tail _ m)
        exact ⟨at_,all_ _ m,hi⟩
      · rintro ⟨at_,lo,hi⟩
        rcases List.mem_cons.mp ((p.exact_ _ _).mpr ⟨at_,lt.le.trans lo,hi⟩) with first|ok
        · exact (lt.not_ge (lo.trans_eq (Prod.mk.inj first).1)).elim
        · exact ok
    · exact ((el.trans_lt width).not_ge (all_ (e.point.1,i.point.1) later)).elim

theorem Ranges.skip (p : Ranges ps l h) (geo : Geometry S T G K)
    (le : l≤z) (back : Below T S l z) : Ranges ps z h := by
  refine ⟨p.sorted,?_⟩
  intro a b
  rw [p.exact_]
  constructor
  · rintro ⟨m,lo,hi⟩
    obtain ⟨width,low⟩ := below_of_band geo m
    refine ⟨m,le_of_not_gt ?_,hi⟩
    intro lt
    obtain ⟨t,u,v⟩ := exists_between (lt_min width lt)
    exact (low t ⟨u,(lt_min_iff.mp v).1⟩).not_ge
      (back t ⟨lo.trans_lt u,(lt_min_iff.mp v).2⟩).le
  · exact fun m => ⟨m.1,le.trans m.2.1,m.2.2⟩


theorem Ranges.head (p : Ranges ps l h) (lt : z<l) : precedes z ps := by
  cases ps with
  | nil => trivial
  | cons v tail => exact lt.trans_le ((p.exact_ v.a.point.1 v.b.point.1).mp List.mem_cons_self).2.1

end DCH.Unified.Merger.DisjointCoreWindow.History
