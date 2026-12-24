module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSiteIndex
import Mathlib.Tactic

/-! The deep splice preserves ordinary order, equality hygiene and all terminal walls. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


theorem candidate_plain (d : Bool) :
    History.plain (candidate x y ll rr stream) d = History.plain x d := by
  rw [History.plain,candidate_serial,revise_ordinary]
  rfl

theorem candidate_spine :
    spine (candidate x y ll rr stream) = spine x := by
  have both : (candidate x y ll rr stream).both = x.both.map (revise ll rr) := by
    rw [Data.both,Data.both,List.map_append]
    rfl
  rw [spine,both,List.length_map,candidate_plain,candidate_plain,spine]

include w
theorem Repaired.terminal (d : Bool) :
    (y.lane d).head? = (x.lane d).head? ∧ (y.lane d).getLast? = (x.lane d).getLast? := by
  by_cases eq : d = b
  · subst d
    obtain ⟨pre,tail,before,after⟩ := w.prepared.model.span
    rw [before,after]
    constructor
    · cases pre <;> rfl
    rw [show pre ++ lo :: a.pivot :: hi :: tail = (pre ++ [lo,a.pivot]) ++ hi :: tail by simp]
    simp only [List.getLast?_append,List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    rfl
  have opp : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [opp,w.prepared.model.other]
  exact ⟨rfl,rfl⟩

theorem Repaired.boundaries (clean : Boundaries x) :
    Boundaries (Codec.candidate x y ll rr stream) := by
  intro d z mz e me
  obtain ⟨z,orig,rfl⟩ := List.mem_map.mp mz
  have prior := clean d z orig e me
  refine ⟨prior.bare,?_⟩
  intro hi l ml wall a ma
  change (y.lane (!d)).head? = _ ∨ (y.lane (!d)).getLast? = _
  rw [(w.terminal _).1,(w.terminal _).2]
  exact prior.terminal hi l ml wall a ma

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
