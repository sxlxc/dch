module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDebits
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRoom
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSpace
import Mathlib.Tactic

/-! Bound the working storage for a batch using the exact old region size. -/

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
open MergerCharges

namespace EnclosedSpan.SweepEdges
variable {g : Heap} {x w : SiteData} {ys : List SiteData} {time : ℕ}
  {p₁ p₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {finalX : Data} {c' e' : ℝ}
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x

open SplitterFast (fastSplitter)
open CertRefine.PerturbBridge (wrap)
set_option maxRecDepth 16384

variable {legalLeft legalRight : Bool} {vs : List Loc}
  {u₁ u₂ : Loc} {start finish : Word} {base g' : Heap}

theorem storage_exposed (used : Bool) (z : SiteData) (edge : HasEdge used z) :
    Refine.fitsStorage z := by
  cases used
  · have emp := (show z.entries = [] ∧ z.storage = ∅ from edge).2
    simp [Refine.fitsStorage,emp]
  obtain ⟨c,⟨v,a,hdr,xs,q,_,eq,sh,_⟩,_⟩ := (show Border.Exposed z from edge)
  unfold Refine.fitsStorage
  rw [hdr.card]
  apply le_trans _ (SplitterFast.room _)
  have len : xs.length ≤ z.inner.length := by
    rw [Splitter.ClosedTree.size_eq eq,SiteData.entries,List.length_zip,List.length_map]
    exact min_le_right _ _
  generalize v 0 = ptr at sh
  cases sh with
  | empty => simp;omega
  | live tree => have := tree.card_le;omega

theorem heads_size (l r : BoundRec) : (Border.heads l r).length ≤ 4 := by
  have one (a : Option ℕ) : a.toList.length ≤ 1 := by cases a <;> simp
  have left := one (l.line.map Line.addr)
  have right := one (r.line.map Line.addr)
  simp only [Border.heads,List.length_append,List.length_cons,List.length_nil]
  omega

theorem arc_size
    (input : PreparedArc job τ legalLeft legalRight g' x w vs p₁ p₂ u₁ u₂ start finish) :
    (allocation x w).length ≤ openRoom * (volume I + xs.length) := by
  have l := storage_exposed _ _ input.recipe.west
  have r := storage_exposed _ _ input.recipe.east
  have len := input.recipe.interval.sub.length_le.trans (lane_size job b)
  simp only [List.length_append] at len
  have pos : 1 ≤ volume I + xs.length := by unfold TieBookWrapper.volume;omega
  have le : 1+x.inner.length+(1+w.inner.length) ≤ 128*(volume I+xs.length) := by omega
  have cap := Nat.mul_le_mul_left fastSplitter.C le
  rw [Nat.mul_add] at cap
  have small := heads_size x.lo w.hi
  unfold Refine.fitsStorage at l r
  simp only [allocation,List.length_append,Finset.length_toList,openRoom]
  rw [Nat.add_mul _ 512,Nat.add_mul _ (fastSplitter.C*128),Nat.mul_assoc fastSplitter.C]
  omega

theorem anchor_size (seg : Border.Interval job.data b τ x.inner p₁ p₂)
    (storage : Refine.fitsStorage x) :
    (pairIds x).length ≤ openRoom * (volume I + xs.length) := by
  have len := seg.sub.length_le.trans (lane_size job b)
  have pos : 1 ≤ volume I + xs.length := by unfold TieBookWrapper.volume;omega
  have le : 1+x.inner.length ≤ 128*(volume I+xs.length) := by omega
  have cap := Nat.mul_le_mul_left fastSplitter.C le
  have small := heads_size x.lo x.hi
  unfold Refine.fitsStorage at storage
  simp only [pairIds,List.length_append,Finset.length_toList,openRoom]
  rw [Nat.add_mul _ 512,Nat.add_mul _ (fastSplitter.C*128),Nat.mul_assoc fastSplitter.C]
  omega

theorem format_room {ids : List ℕ} {bound : ℕ}
    (old : Region g base ids) (now : Region g' base (ys.flatMap SiteData.ids))
    (clean : ∀ z ∈ ys, Clean g' z) (before : ids.length ≤ bound)
    (small : g'.keys.card ≤ g.keys.card + bound) :
    g'.keys.card + Normal.room ys.reverse ≤ g.keys.card + 5*bound := by
  have sz := old.cardinality
  have final := now.cardinality
  have cap := Normal.room_le clean
  have eq : Normal.room ys.reverse = Normal.room ys := by simp [Normal.room]
  omega

theorem MachineArc.Receipt.format_space {inv : Signals} {after : Store MachineArc.Device 10}
    (doc : MachineArc.Receipt job τ legalLeft legalRight inv g x w p₁ p₂ u₁ u₂ start finish after ys time)
    (input : PreparedArc job τ legalLeft legalRight g' x w vs p₁ p₂ u₁ u₂ start finish)
    (small : after.size ≤ g.keys.card + openRoom*(volume I + xs.length)) :
    after.size + Normal.room ys.reverse ≤ g.keys.card + (5*openRoom)*(volume I + xs.length) := by
  rw [Nat.mul_assoc]
  obtain ⟨base,old,_,now⟩ := doc.layout
  obtain ⟨_,_,_,rfl,_,done⟩ := doc.result
  obtain ⟨_,_,_,_,_,_,ok,_⟩ := done.frame
  exact format_room old now ok.1.clean (arc_size input) small

theorem Anchor.Outcome.format_space {t : Forward.Memory}
    (paid : Anchor.Outcome job τ g x p₁ p₂ t ys time)
    (seg : Border.Interval job.data b τ x.inner p₁ p₂)
    (storage : Refine.fitsStorage x)
    (small : t.size ≤ g.keys.card + openRoom*(volume I + xs.length)) :
    t.size + Normal.room ys.reverse ≤ g.keys.card + (5*openRoom)*(volume I + xs.length) := by
  rw [Nat.mul_assoc]
  obtain ⟨base,old,_,now,clean,_⟩ := paid.layout
  exact format_room old now clean (anchor_size seg storage) small

end EnclosedSpan.SweepEdges
end DCH.Unified.Merger.PhysMergerFinal.Finish
