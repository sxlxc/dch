module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CoalescingStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open ArchiveWindow
variable {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {blocks : List (HeldSegment S D tab)}
    {mode : BandJob → HeldSegment S D tab → Prop} {f h g : Heap}
    {rel : SiteBand S T H → SiteData → Prop} {w v : Word}
    {raw bs : List (SiteBand S T H)} {zs : List SiteData}
    {e r : EdgeEquality S T H} {j : BandJob}

theorem CoalescingStack.skip_sweep (tail : CoalescingStack mode f rel h w bs zs blocks)
    (rows : ReverseBatch g v raw h w none) (acc : List (SiteBand S T H)) :
    sweep (raw ++ bs) none acc = sweep bs none acc := by
  cases rows with
  | cuts | orphan => rfl
  | @flush _ _ _ _ _ e xs rows =>
    cases rows with
    | mk _ _ _ more =>
      change sweep (cutBands xs ++ bs) (some e) acc = _
      rw [sweep_cuts,tail.barrier more.barrier]

theorem ReverseBatch.pair_sweep (rows : ReverseBatch g v raw h w (some (e,r,j)))
    (bs acc : List (SiteBand S T H)) :
    sweep (raw ++ bs) none acc =
      sweep bs none (.reversed (.equality e) (.equality r) :: acc) := by
  cases rows with
  | whole => rfl
  | @join _ _ _ _ _ b _ _ _ xs _ =>
    simp only [List.cons_append,List.append_assoc]
    change sweep (cutBands xs ++ .reversed (.equality e) (.cut b) :: bs) (some r) acc = _
    rw [sweep_cuts]
    rfl

theorem CoalescingStack.sweep_spec (a : CoalescingStack mode f rel h w bs zs blocks) :
    ∃ ys : List (SiteBand S T H), (∀ acc, sweep bs none acc = ys ++ acc) ∧
      (ys.filter isForward).Forall₂ rel zs.reverse ∧
      blocks.reverse.map Seeding.columns = ys.filterMap reverseColumns := by
  induction a with
  | nil => exact ⟨[],fun _ => rfl,.nil,rfl⟩
  | skip tail rows ih =>
    obtain ⟨ys,eq,p,q⟩ := ih
    exact ⟨ys,fun acc => (tail.skip_sweep rows acc).trans (eq _),p,q⟩
  | @ordinary _ _ bs _ _ l r _ _ _ _ model _ ih =>
    obtain ⟨ys,eq,p,q⟩ := ih
    refine ⟨ys ++ [.ordinary (.normal l r)],fun acc => ?_,?_,?_⟩
    · rw [List.append_assoc];exact eq _
    · rw [List.reverse_cons,List.filter_append]
      apply List.forall₂_reverse_iff.mp
      rw [List.reverse_append,List.reverse_append]
      exact .cons model (List.forall₂_reverse_iff.mpr p)
    rw [List.filterMap_append,q];simp [reverseColumns]
  | @pair _ _ _ _ _ _ _ _ _ block e r _ rows _ ends ih =>
    obtain ⟨ys,eq,p,q⟩ := ih
    refine ⟨ys ++ [.reversed (.equality e) (.equality r)],fun acc => ?_,?_,?_⟩
    · rw [rows.pair_sweep,eq,List.append_assoc,List.singleton_append]
    · simpa [isForward] using p
    rw [List.reverse_cons,List.map_append,List.map_singleton,ends,List.filterMap_append,q]
    rfl

theorem CoalescingStack.models (a : CoalescingStack mode f rel h w bs zs blocks) :
    ((interiorBands bs.reverse).filter isForward).Forall₂ rel zs.reverse ∧
      blocks.reverse.map Seeding.columns = (interiorBands bs.reverse).filterMap reverseColumns := by
  obtain ⟨ys,eq,p,q⟩ := a.sweep_spec
  have res : interiorBands bs.reverse = ys := by
    have h := congrArg Prod.snd (scanBands_spec bs.reverse)
    rw [List.reverse_reverse] at h
    apply h.symm.trans
    exact (eq []).trans (List.append_nil _)
  rw [res];exact ⟨p,q⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
