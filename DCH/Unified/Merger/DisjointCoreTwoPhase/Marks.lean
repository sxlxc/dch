module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveHead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch
namespace Phase

def marks (d : BoundRec) : Finset Point :=
  if (d.kind = .established ∨ d.kind = .awaiting) ∧ !d.vertex.virtual
  then {d.vertex.point.pt} else ∅

def origins : List SiteData → Finset Point
  | [] => ∅
  | z::zs => marks z.lo ∪ marks z.hi ∪ origins zs

theorem origins_append (xs ys : List SiteData) :
    origins (xs ++ ys) = origins xs ∪ origins ys := by
  induction xs <;> simp_all [origins,Finset.union_assoc]

theorem origins_reverse (xs : List SiteData) : origins xs.reverse = origins xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,origins_append,ih,Finset.union_comm]
    simp [origins]

variable {s u t : State} {z : SiteData} {l r w : Word} {sites : List SiteData}
    {act : Action} {spent : ℕ}

theorem split_marks {c : ProtectedColoring z.entries.length} {n k : ℕ} {f : Heap}
    (out : Answer u t z c f l r n k sites) :
    ∃ e : Finset Point, e.card ≤ (if sites.length = 2 then 1 else 0) ∧
      origins sites ⊆ origins [z] ∪ e := by
  rcases out with ⟨_,root,p,h,rfl,_⟩|⟨_,_,_,_,_,_,_,x,y,rfl,_,_,_,_,_,_,_,_,_,ch,_⟩
  · exact ⟨∅,by simp,Finset.subset_union_left⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,v,_,_,_,_,rfl,rfl⟩ := ch.created
  refine ⟨{v.point.pt},by simp,?_⟩
  intro p m
  have mem (d : BoundRec) : p ∈ marks d ↔ ((d.kind = .established ∨ d.kind = .awaiting) ∧
      !d.vertex.virtual) ∧ p = d.vertex.point.pt := by unfold marks;split <;> simp_all
  simp [origins,Divide.child,takeSite,dropSite,mem,Divide.pending] at m ⊢
  tauto

theorem new_marks (out : LocalOutput s u t z l r w act sites spent) :
    ∃ e : Finset Point, e.card ≤ selections act sites ∧ origins sites ⊆ origins [z] ∪ e := by
  cases out with
  | @ray back y stop d a b rt S T G τ c _ _ eq was =>
    subst y
    refine ⟨∅,by simp,?_⟩
    cases back <;> simp [DisjointCoreFront.boundary] at was <;>
      simp [origins,Scan.finished,Scan.installHit,marks,was]
  | probe _ answer => exact split_marks answer
  | reopen _ _ answer => exact split_marks answer
  | @walk back c τ S T G e y result =>
    refine ⟨∅,by simp,?_⟩
    obtain ⟨inv,changed,other,_⟩ := result
    cases back <;> simp [DisjointCoreFront.boundary] at inv changed other <;>
      simp [origins,changed,other,Crossing.Contact.bound,marks,inv]
  | reversed => exact ⟨∅,by simp,Finset.subset_union_left⟩
  | terminal _ _ _ eq =>
    subst_vars
    exact ⟨∅,by simp,Finset.subset_union_left⟩

end Phase

end DCH.Unified.Merger.DisjointCoreTwoPhase
