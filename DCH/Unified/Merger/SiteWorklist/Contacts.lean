module

public import DCH.Unified.Merger.SiteWorklist.General
public import DCH.Unified.Merger.SiteWorklist.Simple
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Active Harvest Fusion Inversion
variable {i : ℕ} {s : State} {base f g h k : Rows 10} {xs ys zs : List Site}
    {bs : List Span} {x : Site}

def pointsTo (i : ℕ) (b : Span) := b.left = .ptr i ∨ b.right = .ptr i
def Seen (i : ℕ) (bs : List Span) := ∃ b ∈ bs, pointsTo i b

theorem put_seen {b : Span} : Seen i (put b bs) ↔ pointsTo i b ∨ Seen i bs := by
  cases bs with
  | nil => simp [Seen,put]
  | cons y ys =>
    by_cases m : b.right = .nil ∧ y.left = .nil
    · simp [Seen,put,m,pointsTo,or_assoc]
    simp [Seen,put,m]

theorem combine_seen {acc : List Span} :
    Seen i (combine bs acc) ↔ Seen i bs ∨ Seen i acc := by
  induction bs generalizing acc with
  | nil => simp [combine,Seen]
  | cons x xs ih =>
    change Seen i (combine xs (put x acc)) ↔ _
    rw [ih,put_seen]
    simp only [Seen,List.mem_cons]
    grind

theorem Packet.Attached.seen (link : Packet.Attached xs bs ys) (m : Seen i bs) :
    Referenced i ys := by
  induction link with
  | nil => simp [Seen] at m
  | @cons x xs b bs ys next _ ih =>
    obtain ⟨z,h,p⟩ := m
    rcases List.mem_cons.mp h with rfl|mem
    · exact ⟨_,List.mem_cons_self,p⟩
    obtain ⟨y,a,t⟩ := ih ⟨z,mem,p⟩
    exact ⟨y,.tail _ a,t⟩

theorem rel_mem (rel : List.Forall₂ Rel xs ys) (m : x ∈ xs) : ∃ y ∈ ys, Rel x y := by
  induction rel with
  | nil => simp at m
  | cons h _ ih =>
    rcases List.mem_cons.mp m with rfl|a
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨y,p,q⟩ := ih a
    exact ⟨y,.tail _ p,q⟩

theorem passContact (lk : f.lookup i = some (contact s)) (m : Referenced i xs)
    (rel : List.Forall₂ Rel (solids xs) ys)
    {packets} (link : Packet.Attached packets (fused f xs) zs) :
    Referenced i ys ∨ Referenced i zs.reverse := by
  obtain ⟨x,mem,side⟩ := m
  cases p : x.cell.polarity
  · left
    have inList : x ∈ solids xs := List.mem_filter.mpr ⟨mem,by simp [p]⟩
    obtain ⟨y,a,w,rfl⟩ := rel_mem rel inList
    exact ⟨_,a,side⟩
  right
  have has : Seen i (fused f xs) := by
    apply combine_seen.mpr
    refine .inl ⟨decode f x,List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨List.mem_reverse.mpr mem,p⟩,rfl⟩,?_⟩
    rcases side with e|e
    · left;simp [decode,Harvest.encode,e,lk,Harvest.endpoint,contact]
    right;simp [decode,Harvest.encode,e,lk,Harvest.endpoint,contact]
  obtain ⟨y,a,t⟩ := link.seen has
  exact ⟨y,List.mem_reverse.mpr a,t⟩

end DCH.Unified.Merger.SiteWorklist
