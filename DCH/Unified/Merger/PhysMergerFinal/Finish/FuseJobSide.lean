module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDetails
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open CreateShortcuts Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}

variable {j : Job} {w : SiteData}

variable {d : Bool} {js : List Job} {ws : List SiteData}
local notation "region" => clippedRegion (upperClosure T)

theorem Details.recast (hit : Details τ j m) (eq : region K = region H) :
    Details τ j (MarkerSchedule.recast eq m) := by
  obtain ⟨⟨p,lp,wp⟩,⟨q,hq,eqr⟩,span⟩ := hit
  refine ⟨?_,?_,span⟩
  · cases p with
    | selected c => exact ⟨.selected (MarkerSchedule.samePoint eq c),lp,wp⟩
    | equality e => exact ⟨.equality ⟨e.point,e.l,e.r,e.edge,e.along,e.column,
        (show e.point ∈ frontier (region K) by rw [eq];exact e.facing)⟩,lp,wp⟩
  cases q with
  | selected c => exact ⟨.selected (MarkerSchedule.samePoint eq c),hq,eqr⟩
  | equality e => exact ⟨.equality ⟨e.point,e.l,e.r,e.edge,e.along,e.column,
      (show e.point ∈ frontier (region K) by rw [eq];exact e.facing)⟩,hq,eqr⟩

theorem Covers.recast (hit : Covers τ js gs) (eq : region K = region H) :
    Covers τ js (gs.map (MarkerSchedule.recast eq)) := by
  obtain ⟨ms,a,rfl⟩ := hit
  refine ⟨ms.map (MarkerSchedule.recast eq),?_,?_⟩
  · induction a with
    | nil => exact .nil
    | cons head _ tail => exact .cons ⟨head.1.recast eq,head.2⟩ tail
  clear a
  induction ms with
  | nil => rfl
  | cons a as ih =>
    have emit : MarkerSchedule.emit (MarkerSchedule.recast eq a) =
        (MarkerSchedule.emit a).map (MarkerSchedule.recast eq) := by
      by_cases h : a.lo.1 < a.hi.1 <;> simp [MarkerSchedule.emit,MarkerSchedule.recast,h]
    rw [List.map_cons,List.flatMap_cons,ih,List.flatMap_cons,List.map_append,emit]

theorem Covers.details (run : Covers τ js gs) (hit : j ∈ js) :
    ∃ m : MarkerGap S T H, Details τ j m ∧ m.lo.1 ≤ m.hi.1 := by
  obtain ⟨_,aligned,rfl⟩ := run
  induction aligned with
  | nil => contradiction
  | cons head _ tail =>
    rcases List.mem_cons.mp hit with rfl|hit
    · exact ⟨_,head⟩
    exact tail hit

theorem jobs_filter (d : Bool) (ss : List SiteData)
    (next : ∀ m e a b, ss = a ++ m::e::b → m.hi.kind = .established → e.polarity = m.polarity) :
    (jobs ss).filter (fun j => j.lane == !d) =
      jobs (ss.filter (fun z => z.polarity == d)) := by
  induction ss with
  | nil => rfl
  | cons m tail ih =>
    have h := ih (fun u v a b ht => next u v (m::a) b (by rw [ht];rfl))
    rw [jobs,List.filter_cons,List.filter_append,h,List.filter_cons]
    by_cases pol : m.polarity = d
    · have first : ((inside m).lane == !d) = true := by simp [inside,pol]
      rw [ite_eq_left first,ite_eq_left (beq_iff_eq.mpr pol),jobs]
      congr 2
      cases tail with
      | nil => rfl
      | cons n ns =>
        by_cases hi : m.hi.kind = .established
        · have left := next m n [] ns rfl hi
          simp [extra,across,hi,left,pol]
        have no (zs : List SiteData) : extra m zs = [] := by cases zs <;> simp [extra,hi]
        rw [no,no,List.filter_nil]
    have first : ((inside m).lane == !d) ≠ true := by simp [inside,pol]
    rw [ite_eq_right first,ite_eq_right (mt beq_iff_eq.mp pol)]
    cases tail with
    | nil => rfl
    | cons n ns =>
      by_cases hi : m.hi.kind = .established <;> simp [extra,across,hi,pol]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
