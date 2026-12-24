module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedTiling
import Mathlib.Tactic

/-! The old archive wings are determined by their column intervals, even when a projected stream is empty. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open Outlook
variable {c : Columns} {x : Data} {e : Bool} {α β : ℝ} {ps qs ms ns : List SiteData}

def Within (c : Columns) (a b : ℝ) (xs : List SiteData) :=
  ∀ z ∈ xs, a ≤ c.lo z ∧ c.lo z < c.hi z ∧ c.hi z ≤ b

theorem extent (it : SpineCore.Interval c α β ps)
    (wide : ∀ z ∈ ps, c.lo z < c.hi z) : α ≤ β ∧ Within c α β ps := by
  induction it with
  | done => exact ⟨le_rfl,fun _ m => by cases m⟩
  | @step a b z zs eq _ ih =>
    obtain ⟨le,bound⟩ := ih fun _ m => wide _ (.tail _ m)
    have l := eq.symm.le.trans (wide _ List.mem_cons_self).le
    refine ⟨l.trans le,?_⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨eq.symm.le,wide _ List.mem_cons_self,le⟩
    exact ⟨l.trans (bound w m).1,(bound w m).2⟩

theorem flanks {other : CandidateTable T}
    (cells : Historical.Sites tab i j) (op : Opposite (K:=R) other cells.bands)
    (fw : List.Forall₂ (History.Corresponds τ) (inside cells) ps)
    (bw : List.Forall₂ (History.Corresponds τ) (outside op) qs)
    (west : Reflects τ S T H (History.plain x (!e)) c)
    (east : Reflects τ T S R (History.plain x e) c)
    (a : ps ⊆ History.plain x (!e)) (b : qs ⊆ History.plain x e)
    (ord : Ordered x c) (read : ∀ d, History.plain x d = lane d (spine x)) :
    Within c i.point.1 j.point.1 ps ∧ Within c i.point.1 j.point.1 qs := by
  obtain ⟨rows,joined⟩ := weave cells op fw bw
  have it := weave_interval cells op (fit_of_rows fw (fun z m => west z (a m)))
    (fit_of_rows bw (fun z m => east z (b m))) joined
  have width : ∀ z ∈ rows.map Prod.snd, c.lo z < c.hi z := by
    intro z mz
    apply ord.width
    rcases List.mem_append.mp (joined.perm.subset mz) with left|right
    · exact (List.mem_filter.mp (read (!e) ▸ a left : z ∈ lane (!e) (spine x))).1
    exact (List.mem_filter.mp (read e ▸ b right : z ∈ lane e (spine x))).1
  have seen := (extent it width).2
  exact ⟨fun z mz => seen z (joined.perm.symm.subset (List.mem_append_left _ mz)),
    fun z mz => seen z (joined.perm.symm.subset (List.mem_append_right _ mz))⟩

theorem selection {γ δ : ℝ} (left : Within c γ α ps) (core : Within c α β ms)
    (right : Within c β δ qs) (ab : α ≤ β) :
    (ps ++ (ms ++ qs)).filter (fun z => decide (c.hi z ≤ α)) = ps ∧
    (ps ++ (ms ++ qs)).filter (fun z => decide (β ≤ c.lo z)) = qs := by
  constructor
  · rw [List.filter_append,List.filter_eq_self.mpr (fun z mz => decide_eq_true (left z mz).2.2),
      List.filter_eq_nil_iff.mpr,List.append_nil]
    intro z mz yes
    rcases List.mem_append.mp mz with m|m
    · exact ((core z m).1.trans_lt (core z m).2.1).not_ge (of_decide_eq_true yes)
    exact (ab.trans_lt ((right z m).1.trans_lt (right z m).2.1)).not_ge (of_decide_eq_true yes)
  rw [←List.append_assoc,List.filter_append,(List.filter_eq_self (l:=qs)).mpr
      (fun z mz => decide_eq_true (right z mz).1),
      List.filter_eq_nil_iff.mpr,List.nil_append]
  intro z mz yes
  rcases List.mem_append.mp mz with m|m
  · exact ((left z m).2.1.trans_le ((left z m).2.2.trans ab)).not_ge (of_decide_eq_true yes)
  exact ((core z m).2.1.trans_le (core z m).2.2).not_ge (of_decide_eq_true yes)

theorem selected {γ δ : ℝ} {l' r' : ℝ} (cut : spine x = us ++ (ms ++ vs))
    (head : SpineCore.Interval c l' r' (spine x)) (mid : SpineCore.Interval c α β ms)
    (ne : ms ≠ []) (width : ∀ z ∈ spine x, c.lo z < c.hi z)
    (plain : History.plain x e = lane e (spine x))
    (shape : History.plain x e = ps ++ (ns ++ qs))
    (sub : ns ⊆ ms) (left : Within c γ α ps) (right : Within c β δ qs) :
    ps = Outlook.side us e ∧ qs = Outlook.side vs e := by
  rw [cut] at width head
  obtain ⟨_,flank,rest⟩ := Sequence.split head
  obtain ⟨_,center,edge⟩ := Sequence.split rest
  obtain ⟨rfl,rfl⟩ := same_end center mid ne
  obtain ⟨ab,piece⟩ := extent mid (fun _ m => width _ (List.mem_append_right _ (List.mem_append_left _ m)))
  have one := selection (extent flank (fun _ m => width _ (List.mem_append_left _ m))).2 piece
    (extent edge (fun _ m => width _ (List.mem_append_right _ (List.mem_append_right _ m)))).2 ab
  have two := selection left (fun _ m => piece _ (sub m)) right ab
  rw [←shape,plain,cut,Sequence.lane] at two
  have commute (g : SiteData → Bool) :
      ((us ++ (ms ++ vs)).filter (fun z => z.polarity == e)).filter g =
      ((us ++ (ms ++ vs)).filter g).filter (fun z => z.polarity == e) := by
    rw [List.filter_filter,List.filter_filter]
    exact List.filter_congr (fun _ _ => Bool.and_comm _ _)
  rw [commute,commute,one.1,one.2] at two
  exact ⟨two.1.symm,two.2.symm⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
