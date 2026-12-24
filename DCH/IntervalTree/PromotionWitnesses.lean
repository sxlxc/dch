module

public import DCH.IntervalTree.Protection
import Mathlib.Tactic

/-! One many-way carry advances all its participating blocks by one
rank. Their old envelope lists may be concatenated for the ghost witness
update. The two extra neighbors at junctions only narrow a witness
interval; every old within-block neighbor remains present. Each promoted
line still witnesses at most two other lines. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Ledger
open Envelope Finset JoinDelete
open scoped Classical

private theorem pairs_left (a b : List Point) : (pairs a).Sublist (pairs (a++b)) := by
  match a with
  | [] => simp [pairs]
  | [x] => simp [pairs]
  | x::y::xs =>
    change List.Sublist ((x,y)::(y,x)::pairs (y::xs)) ((x,y)::(y,x)::pairs ((y::xs)++b))
    exact (pairs_left (y::xs) b).cons_cons _ |>.cons_cons _
termination_by a.length

private theorem pairs_right (a b : List Point) : (pairs b).Sublist (pairs (a++b)) := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    cases rest : xs++b with
    | nil =>
      have e : b = [] := (List.append_eq_nil_iff.mp rest).2
      simp [e,pairs]
    | cons y ys =>
      rw [List.cons_append,rest]
      exact (rest ▸ ih).cons _ |>.cons _

def oldVertices (blocks : Finset (Finset Point)) := blocks.biUnion vertexFinset
def envelopeList (blocks : Finset (Finset Point)) := blocks.toList.flatMap UpperChain

theorem envelopeList_nodup (bs : Finset (Finset Point)) (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint) :
    (envelopeList bs).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun S _ => (upperChain_increasing S).imp fun h e => h.ne (congrArg Prod.fst e),?_⟩
  apply bs.nodup_toList.imp_of_mem
  intro a b ha hb ne x hx y hy eq
  exact disjoint_left.mp (apart (mem_toList.mp ha) (mem_toList.mp hb) ne)
    (upperVertices_subset _ (mem_upperChain.mp hx)) (eq ▸ upperVertices_subset _ (mem_upperChain.mp hy))

theorem envelopeList_mem {bs : Finset (Finset Point)} {p : Point} (hp : p ∈ envelopeList bs) :
    p ∈ bs.biUnion id := by
  obtain ⟨B,hb,on⟩ := List.mem_flatMap.mp hp
  exact mem_biUnion.mpr ⟨B,mem_toList.mp hb,upperVertices_subset _ (mem_upperChain.mp on)⟩

theorem retained_neighbors (bs : Finset (Finset Point)) {S : Finset Point} (mem : S ∈ bs) :
    (pairs (UpperChain S)).Sublist (pairs (envelopeList bs)) := by
  obtain ⟨left,right,eq⟩ := List.append_of_mem (mem_toList.mpr mem)
  have h : envelopeList bs = (left.flatMap UpperChain)++(UpperChain S++right.flatMap UpperChain) := by
    simp [envelopeList,eq]
  rw [h]
  exact (pairs_left _ _).trans (pairs_right _ _)

def hiddenByMerge (bs : Finset (Finset Point)) (held : Finset Point) :=
  (oldVertices bs ∩ held) \ vertexFinset (bs.biUnion id)

theorem merged_safe (s : Ledger) (bs : Finset (Finset Point)) (held : Finset Point) (span : Point → Set ℝ)
    (valid : ∀ S ∈ bs, Safe s S held span)
    (fits : ∀ S ∈ bs, ∀ p ∈ vertexFinset S, p ∈ held → activity S p ⊆ span p) :
    Safe (s.promote (envelopeList bs) (hiddenByMerge bs held)) (bs.biUnion id) held span := by
  intro q hq
  obtain ⟨m,off⟩ := mem_sdiff.mp hq
  obtain ⟨live,stored⟩ := mem_inter.mp m
  obtain ⟨old,hOld,qOld⟩ := mem_biUnion.mp live
  by_cases was : q ∈ oldVertices bs
  · obtain ⟨S,hS,vS⟩ := mem_biUnion.mp was
    have newly : q ∈ hiddenByMerge bs held := mem_sdiff.mpr ⟨mem_inter.mpr ⟨was,stored⟩,off⟩
    apply Or.inr
    rw [promote_row,ite_eq_left newly]
    obtain ⟨pre,post,cut⟩ := List.append_of_mem (mem_upperChain.mpr (mem_vertexFinset.mp vS))
    have cert := witness_activity _ (vertex_links cut)
    let neigh := witnesses (Merger.links pre q post)
    have subset : neigh ⊆ (((pairs (envelopeList bs)).toFinset.filter fun e => e.1 = q).image Prod.snd) := by
      intro w hw
      have nd := (upperChain_increasing S).imp fun a e => a.ne (congrArg Prod.fst e)
      have localPair : (q,w) ∈ pairs (UpperChain S) := by
        rw [cut] at nd ⊢; exact (pairs_witness nd).mpr hw
      exact mem_image.mpr ⟨(q,w),mem_filter.mpr ⟨List.mem_toFinset.mpr ((retained_neighbors bs hS).mem localPair),rfl⟩,rfl⟩
    refine ⟨?_,(activity_antitone subset q).trans (cert.2.2 ▸ fits S hS q vS stored)⟩
    intro w hw
    obtain ⟨⟨u,w⟩,en,rfl⟩ := mem_image.mp hw
    exact envelopeList_mem (by
      by_contra hn
      exact (pair_target hn u) (List.mem_toFinset.mp (mem_filter.mp en).1))
  · have missed : q ∉ hiddenByMerge bs held := fun h => was (mem_inter.mp (mem_sdiff.mp h).1).1
    have oldOff : q ∉ vertexFinset old := fun h => was (mem_biUnion.mpr ⟨old,hOld,h⟩)
    rcases valid old hOld q (mem_sdiff.mpr ⟨mem_inter.mpr ⟨qOld,stored⟩,oldOff⟩) with coin|⟨sub,fit⟩
    · exact .inl coin
    · apply Or.inr
      rw [promote_row,ite_eq_right missed]
      exact ⟨sub.trans (fun p hp => mem_biUnion.mpr ⟨old,hOld,hp⟩),fit⟩

end DCH.IntervalTree.Ledger
