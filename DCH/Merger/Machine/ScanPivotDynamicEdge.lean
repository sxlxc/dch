module

public import DCH.Merger.Machine.ScanPivotDynamicFinish
public import DCH.Splitter.ProbeDynamicRoom
import Mathlib.Tactic

/-! A trimming comparison reads an exposed digit without invoking pop. It follows the heap pointer for the current endpoint and keeps the same layout on success. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

open CandidateWindow
variable {sl : Slice (SiteInput S)} {tree : Tower Ptr 0}

def edge (d : Bool) : Tower Ptr 0 → Option Ptr
  | .empty => none
  | .single b => some b.lo
  | .tier l r _ => (side d l r).rows.head?.map Block.lo

theorem edge_spec (d : Bool) (v : Tower Ptr 0) :
    edge d v=(view d v).head?.map Block.lo := by
  cases v with
  | empty => rfl
  | single => rfl
  | tier l r m =>
    have ne : (side d l r).rows≠[] := List.ne_nil_of_length_pos (side d l r).small.1
    rw [edge,Dynamic.view,List.append_assoc,List.head?_append_of_ne_nil _ ne]

def direction : TrimSide → Bool
  | .low => false
  | .high => true

def flank {α : Type} (dir : TrimSide) (x : α) (xs : List α) :=
  match dir with | .low => x::xs | .high => xs++[x]

theorem pop_ok {dir : TrimSide} {u : Ptr} {ys : List Ptr} (eq : items tree=flank dir u ys) :
    edge (direction dir) tree=some u ∧ items (peel (direction dir) tree).1=ys ∧
    (peel (direction dir) tree).2.2+Dynamic.bank (peel (direction dir) tree).1≤Dynamic.bank tree+4 := by
  obtain ⟨restore,count,paid⟩ := peel_spec (direction dir) tree
  refine ⟨?_,?_,paid⟩
  · rw [edge_spec]
    cases dir with
    | low =>
      rw [direction,←List.head?_map]
      exact congrArg List.head? eq
    | high =>
      rw [direction,show view true tree=_ from view_flip false tree,←List.head?_map,List.map_reverse]
      change (items tree).reverse.head?=_
      rw [eq,flank,List.reverse_append]
      rfl
  · rw [eq] at count restore
    have len : (peel (direction dir) tree).2.1.length=1 := by
      cases dir <;> simp [flank] at count ⊢ <;> omega
    obtain ⟨x,e⟩ := List.length_eq_one_iff.mp len
    rw [e] at restore
    cases dir with
    | low =>
      simp only [direction,flank,Bool.false_eq_true,↓reduceIte,List.singleton_append,List.cons.injEq] at restore
      exact restore.2.symm
    | high =>
      have rev := congrArg List.reverse restore
      simp only [direction,flank,↓reduceIte,List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.cons.injEq] at rev
      exact List.reverse_injective rev.2.symm

theorem expose (dir : TrimSide) (win : Window heap loc sl xs) (pos : 0<sl.size) :
    ∃u ys,xs=flank dir u ys ∧ decode heap u=some (view (dir.endpoint sl pos)) ∧
      Window heap loc (dir.shorten sl pos) ys := by
  have seq := dir.decompose sl pos
  have long : 0<xs.length := by rw [win.length];exact pos
  have labels := win.labels
  have names := win.names
  rw [seq] at labels names
  cases dir with
  | low =>
    cases xs with
    | nil => simp at long
    | cons u ys =>
      simp only [List.map_cons,List.cons.injEq,Function.comp_apply] at labels names
      exact ⟨u,ys,rfl,labels.1,(win.segment.parts 1).2,labels.2,names.2⟩
  | high =>
    cases xs using List.reverseRecOn with
    | nil => simp at long
    | append_singleton ys u =>
      have a := congrArg List.reverse labels
      have b := congrArg List.reverse names
      simp only [List.map_append,List.map_singleton,List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.cons.injEq,Function.comp_apply] at a b
      have seg := (win.segment.parts ys.length).1
      rw [List.take_left] at seg
      exact ⟨u,ys,rfl,a.1,seg,List.reverse_injective a.2,List.reverse_injective b.2⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
