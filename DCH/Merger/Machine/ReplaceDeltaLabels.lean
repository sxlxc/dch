module

public import DCH.Merger.Machine.ReplaceDeltaCompare
import Mathlib.Tactic

/-! Relate a public address comparison to a geometric event comparison. Equal addresses have equal homogeneous columns and hence equal points on the stationary roof. -/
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


structure Identified (h : Storage) (U : Finset Point) (label : Point → ℕ) (ps : List Point) : Prop where
  distinct : ps.Nodup
  column : ∀q∈ps,Column h (label q,q.1)
  roof : ∀q∈ps,atColumn U q.1=finiteTag q

theorem Identified.same (l : Identified h U label ps) (r : Identified h U label qs)
    (pa : a∈ps) (pb : b∈qs) (addr : label a=label b) : a=b := by
  have eq : a.1=b.1 := (l.column _ pa).unique (r.column _ pb) addr
  exact congrArg Tagged.point ((l.roof _ pa).symm.trans ((congrArg (atColumn U) eq).trans (r.roof _ pb)))

theorem Identified.once (l : Identified h U label ps) : (ps.map label).Nodup :=
  l.distinct.map_on (fun _ m _ n addr => l.same l m n addr)

theorem Identified.live (l : Identified h U label ps) : ∀i∈ps.map label,i∈h.keys := by
  intro i m
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,num,_⟩ := l.column _ mq
  exact Retained.read_live num

def changedPoints (ps qs : List Point) := ps.filter fun p => decide (p∉qs)

def records (label : Point → ℕ) (ps : List Point) : List Row :=
  ps.map (fun p => (label p,p.1))

theorem difference_ids (l : Identified h U label ps) (r : Identified h U label qs) :
    onlyIn (ps.map label) (qs.map label)=addresses (records label (changedPoints ps qs)) := by
  simp only [onlyIn,CertificateDifference.addresses,records,changedPoints,List.filter_map,List.map_map,Function.comp_def]
  apply congrArg (List.map label)
  apply List.filter_congr
  intro p mem
  simp only [List.mem_map]
  have eq : (∃q∈qs,label q=label p) ↔ p∈qs := by
    constructor
    · rintro ⟨q,m,addr⟩
      exact r.same l m mem addr ▸ m
    · exact fun m => ⟨_,m,rfl⟩
  simp [eq]

theorem Identified.changed (l : Identified h U label ps) (qs : List Point) :
    Identified h U label (changedPoints ps qs) := by
  have sub : (changedPoints ps qs).Sublist ps := List.filter_sublist
  exact ⟨l.distinct.sublist sub,fun _ m => l.column _ (sub.subset m),fun _ m => l.roof _ (sub.subset m)⟩

theorem Identified.rows (l : Identified h U label ps) :
    ∀r∈records label ps,Column h r ∧ r.1=label (atColumn U r.2).point := by
  intro row m
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp m
  refine ⟨l.column _ mem,?_⟩
  change label p=label (atColumn U p.1).point
  rw [l.roof _ mem]
  rfl

theorem Identified.tags (l : Identified h U label ps) :
    (labelled U (records label ps)).map Prod.snd=ps.map finiteTag := by
  simp only [labelled,records,List.map_map,Function.comp_def]
  exact List.map_congr_left l.roof

end Difference

end DCH.Merger.Physical.PaperReplace
