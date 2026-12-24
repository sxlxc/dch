module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit SymbolicCreate Bridge
namespace Anchors

theorem crossing_mem {e : Event} (A B : List Segment) (m : e ∈ contacts A B) :
    ∃ a ∈ A, ∃ b ∈ B, crossing a b = some e := by
  match A,B with
  | [],_ => simp [contacts] at m
  | _::_,[] => simp [contacts] at m
  | a::A,b::B =>
    rw [contacts,List.mem_append] at m
    rcases m with first|rest
    · exact ⟨a,List.mem_cons_self,b,List.mem_cons_self,by simpa using first⟩
    split at rest
    · obtain ⟨x,u,y,v,z⟩ := crossing_mem A (b::B) rest
      exact ⟨_,.tail _ u,_,v,z⟩
    obtain ⟨x,u,y,v,z⟩ := crossing_mem (a::A) B rest
    exact ⟨_,u,_,.tail _ v,z⟩
termination_by A.length+B.length
decreasing_by all_goals simp

theorem segment_mem {e : Segment} {vs : List Loc} (m : e ∈ segments (vs.map Loc.point))
    (ne : e.1 ≠ e.2) : ∃ a b, Consecutive vs a b ∧ e = (a.point,b.point) := by
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    rw [List.map_cons,segments,List.mem_cons] at m
    rcases m with rfl|m
    · cases vs with
      | nil => exact (ne rfl).elim
      | cons b ys => exact ⟨a,b,⟨[],ys,rfl⟩,rfl⟩
    obtain ⟨u,v,⟨xs,ys,rfl⟩,eq⟩ := ih m
    exact ⟨u,v,⟨a::xs,ys,rfl⟩,eq⟩

theorem distinct {a b : Segment} (rise : rises a b) : a.1 ≠ a.2 ∧ b.1 ≠ b.2 := by
  simp only [rises,Bool.and_eq_true,beq_iff_eq] at rise
  obtain ⟨⟨⟨l,r⟩,p⟩,q⟩ := rise
  constructor
  · intro e;rw [e,r] at l;contradiction
  intro e;rw [e,q] at p;contradiction

def Cross (xs ys : List Loc) (z : SymX) :=
  ∃ a u v b, Consecutive xs a u ∧ Consecutive ys v b ∧
    z = .meet a.point u.point v.point b.point ∧
    (rises (a.point,u.point) (v.point,b.point) ∨ rises (v.point,b.point) (a.point,u.point))

theorem from_events {xs ys : List Loc} {e : Event}
    (m : e ∈ contacts (segments (xs.map Loc.point)) (segments (ys.map Loc.point))) :
    Cross xs ys e.1 := by
  obtain ⟨a,ma,b,mb,h⟩ := crossing_mem _ _ m
  unfold crossing at h
  split at h
  next yes =>
    have r := Bool.or_eq_true_iff.mp yes
    have ne : a.1 ≠ a.2 ∧ b.1 ≠ b.2 := r.elim distinct (fun v => (distinct v).symm)
    obtain ⟨p,q,ij,rfl⟩ := segment_mem ma ne.1
    obtain ⟨u,v,kl,rfl⟩ := segment_mem mb ne.2
    exact ⟨_,_,_,_,ij,kl,by rw [← Option.some.inj h],r⟩
  contradiction

end Anchors
end DCH.Unified.Merger.DisjointCoreCreate
