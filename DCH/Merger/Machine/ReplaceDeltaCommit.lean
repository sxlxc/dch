module

public import DCH.Merger.Machine.ReplaceDeltaLabels
import Mathlib.Tactic

/-! Produce the two exact labelled streams for the bridge stage. The comparison touches no archive position, owner cell, or saved source incidence. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

open Cslib.Algorithms.Lean
namespace Difference
variable {i j : ℕ} {f : Fin 9} {h k : Storage} {xs ys zs : List ℕ} {s t : Mem}

variable {U : Finset Point} {ps qs : List Point} {a b : Point} {label : Point → ℕ}


theorem changed_tags (ps qs : List Point) :
    ((changedPoints ps qs).map finiteTag).toFinset=(ps.map finiteTag).toFinset \ (qs.map finiteTag).toFinset := by
  ext z
  simp only [changedPoints,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,Finset.mem_sdiff]
  constructor
  · rintro ⟨p,⟨m,n⟩,rfl⟩
    refine ⟨⟨p,m,rfl⟩,?_⟩
    rintro ⟨q,mq,e⟩
    have eq : q=p := congrArg Tagged.point e
    exact n (eq ▸ mq)
  · rintro ⟨⟨p,m,rfl⟩,n⟩
    exact ⟨p,⟨m,fun h => n ⟨_,h,rfl⟩⟩,rfl⟩

variable {I J : Inputs} {d : Bool} {pub : Point → EndRow}

def names (pub : Point → EndRow) (q : Point) := (pub q).addr

theorem publish (prev : ℕ)
    (left : Identified s.heap (J.side (!d)).toFinset (names pub) ps)
    (right : Identified s.heap (J.side (!d)).toFinset (names pub) qs)
    (gone : (ps.map finiteTag).toFinset \ (qs.map finiteTag).toFinset=finiteTags I \ finiteTags J)
    (born : (qs.map finiteTag).toFinset \ (ps.map finiteTag).toFinset=finiteTags J \ finiteTags I)
    (small : ps.length≤25) :
    let call := commit s (ps.map (names pub)) (qs.map (names pub))
    Committed I J d s call.ret ∅ prev [] pub
      (records (names pub) (changedPoints ps qs)) (records (names pub) (changedPoints qs ps)) ∧
    call.time≤217*qs.length+315 := by
  have nd : Function.Injective finiteTag := fun _ _ e => congrArg Tagged.point e
  obtain ⟨run,paid⟩ := committed s (ps.map (names pub)) (qs.map (names pub))
    (by simpa using small) (fun _ m => (List.mem_append.mp m).elim (left.live _) (right.live _))
    left.once right.once
  rw [List.length_map] at paid
  rw [difference_ids left right,difference_ids right left] at run
  have a := left.changed qs
  have b := right.changed ps
  refine ⟨⟨⟨run.low,run.left,run.high,run.right,?_,?_,?_,?_⟩,
    run.columns (fun r m => (b.rows r m).1),?_,run.keys,?_,run.ports⟩,paid⟩
  · rw [a.tags,changed_tags,gone]
  · rw [b.tags,changed_tags,born]
  · rw [a.tags]; exact a.distinct.map nd
  · rw [b.tags]; exact b.distinct.map nd
  · intro r m
    exact (List.mem_append.mp m).elim (fun n => (a.rows r n).2) (fun n => (b.rows r n).2)
  · refine ⟨?_,fun _ _ m => m,run.refs,fun _ m => m.elim⟩
    intro i f _ _ _ off
    rw [CertificateDifference.addresses,List.map_append] at off
    exact run.frame i f off

end Difference

end DCH.Merger.Physical.PaperReplace
