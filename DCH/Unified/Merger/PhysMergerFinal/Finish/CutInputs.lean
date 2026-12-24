module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutSeparate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutDuo
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutCommitFrame
import Mathlib.Tactic

/-! Integration of the two actual preparation outputs with the bridge
execution. Scratch allocation and subsequent release are disjoint even
when both preparations use the same root. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {enc : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}


open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open BackPrep (FreshSites siteLinkHeap)
variable {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}
open BackChain (Preparation Agrees)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}
variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}
  {finalHeap : Heap}


namespace WiredBatch
open Replay (saved Duo)
open Retiring.Choice (part writes)
variable (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')

include a actual edit w₀ e₀


theorem duo_of_reads (pair : Pair west east ⟨lane,wire.heap⟩)
    (done : Bridged (proposal job events div jobs pair w e' win) qs rs finalHeap)
    (L : Replay.Reads pair.l (part pair.l (limbs job false)))
    (R : Replay.Reads pair.r (part pair.r (limbs job true))) :
    ∃ s t, Duo pair.l.plan pair.r.plan finalHeap pair.l.output.heap pair.r.output.heap
      (Replay.saved pair.l) s (Replay.saved pair.r) t (part pair.l (limbs job false))
      (part pair.r (limbs job true)) ∧ s.Disjoint wire.heap ∧ t.Disjoint pair.l.output.heap := by
  obtain ⟨s,left,free⟩ := Replay.foot L
  obtain ⟨t,right,fresh⟩ := Replay.foot R
  let A := (Replay.saved pair.l).keys ∪ s.keys ∪ (part pair.l (limbs job false)).keys
  let B := (Replay.saved pair.r).keys ∪ t.keys ∪ (part pair.r (limbs job true)).keys
  have one : A ⊆ pair.l.output.heap.keys := Finset.subset_union_left.trans left.live
  have two : B ⊆ pair.r.output.heap.keys := Finset.subset_union_left.trans right.live
  have old : wire.heap.keys ⊆ pair.l.output.heap.keys := prep_grows pair.l
  have leftOf {i} (m : i ∈ A) : i ∈ limbs job false ∨ i ∈ s := by
    rcases Finset.mem_union.mp m with n | n
    · rcases Finset.mem_union.mp n with n | n
      · exact .inl (pair.left.writes_in (Finset.mem_union_left _ (Finset.mem_union_right _ n)))
      exact .inr (Finmap.mem_keys.mp n)
    exact .inl (Choice.part_keys _ _ n)
  have rightOf {i} (m : i ∈ B) : i ∈ limbs job true ∨ i ∈ t := by
    rcases Finset.mem_union.mp m with n | n
    · rcases Finset.mem_union.mp n with n | n
      · exact .inl (pair.right.writes_in (Finset.mem_union_left _ (Finset.mem_union_right _ n)))
      exact .inr (Finmap.mem_keys.mp n)
    exact .inl (Choice.part_keys _ _ n)
  have before (i) (m : i ∈ limbs job false ∨ i ∈ limbs job true) : i ∈ wire.heap := by
    rcases m with m | m
    · exact Finmap.mem_keys.mp (a.stored.1.view.live m)
    exact Finmap.mem_keys.mp (a.stored.2.view.live m)
  have dis : Disjoint A pair.r.writeRows := by
    apply Finset.disjoint_left.mpr
    intro i n k
    obtain ⟨_,apart⟩ := pair.right.safe actual edit
      (Finset.mem_union_left _ (Finset.mem_union_left _ k))
    exact (leftOf n).elim apart (fun m => free _ m (before i (.inr (pair.right.touched k))))
  have same := pair.r.agrees one dis
  have read {i : ℕ} := a.protected_row (i:=i) actual edit pair w₀ e₀ done
  refine ⟨s,t,⟨left,right,?_,?_,?_,?_⟩,free,fresh⟩
  · intro i n
    refine (read (same.mem n (Finmap.mem_keys.mp (one n))) ?_).trans (same _ n)
    rcases leftOf n with m | m
    · exact .inl ⟨_,m⟩
    exact .inr (free _ m)
  · intro i n
    apply read (Finmap.mem_keys.mp (two n))
    rcases rightOf n with m | m
    · exact .inl ⟨_,m⟩
    exact .inr fun z => fresh _ m (Finmap.mem_keys.mp (old (Finmap.mem_keys.mpr z)))
  · apply Finset.disjoint_left.mpr
    intro i n k
    have no (m : i ∈ writes pair.l) : False := by
      obtain ⟨_,apart⟩ := pair.left.safe actual edit m
      exact (rightOf n).elim apart (fun z => fresh _ z
        (Finmap.mem_keys.mp (old (Finmap.mem_keys.mpr (before i (.inl (pair.left.writes_in m)))))))
    rcases Finset.mem_union.mp k with k | k
    · rcases Finset.mem_union.mp k with k | k
      · exact no (Finset.mem_union_left _ (Finset.mem_union_right _ k))
      rcases rightOf n with z | z
      · exact free _ (Finmap.mem_keys.mp k) (before _ (.inr z))
      exact fresh _ z (Finmap.mem_keys.mp (one (Finset.mem_union_left _ (Finset.mem_union_right _ k))))
    exact no (Finset.mem_union_right _ k)
  erw [pair.left.plan.2.2.2.1]
  have key : low_.entry.root ∈ limbs job false := Finset.mem_insert_self ..
  intro n
  rcases Finset.mem_union.mp n with n | n
  · exact (pair.right.safe actual edit
      (Finset.mem_union_left _ (Finset.mem_union_right _ n))).2 key
  exact fresh _ (Finmap.mem_keys.mp n) (Finmap.mem_keys.mp (old (a.stored.1.view.live key)))

theorem duo (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (done : Bridged (proposal job events div jobs pair w e' win) qs rs finalHeap) :
    ∃ s t, Duo pair.l.plan pair.r.plan finalHeap pair.l.output.heap pair.r.output.heap
      (Replay.saved pair.l) s (Replay.saved pair.r) t (part pair.l (limbs job false))
      (part pair.r (limbs job true)) ∧ s.Disjoint wire.heap ∧ t.Disjoint pair.l.output.heap :=
  a.duo_of_reads actual edit w₀ e₀ pair done
    (pair.left.blank_reads (view_ext actual edit false) a.stored.1)
    (pair.right.blank_reads (view_ext actual edit true)
      (a.stored.2.after_left actual edit pair.left))

theorem cut_input (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (done : Bridged (proposal job events div jobs pair w e' win) qs rs finalHeap) :
    ∃ f, CutInput pair.l.plan pair.r.plan finalHeap f := by
  obtain ⟨_,_,z,_⟩ := a.duo actual edit w₀ e₀ pair done
  exact ⟨_,z.cut⟩

end WiredBatch
end DCH.Unified.Merger.PhysMergerFinal.Finish
