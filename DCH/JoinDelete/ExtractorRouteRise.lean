module

public import DCH.JoinDelete.ExtractorRouteTower
import Mathlib.Tactic

/-! The three visibility cases for a remaining leaf point preserve its access path. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

variable {x' y' : Site} {S T R U : Finset Point} {node j : ℕ}
  {slots next : Point → List ℕ} {small large : List Point}

theorem OnPath.start (left : Added h x l A (UpperChain (S∪R)))
    (right : Added h y r B (UpperChain (S∪R∪U))) (slots : Point → List ℕ) :
    OnPath h x y l r (added (added slots A) B) S R U := by
  intro p _ hp
  obtain ⟨i,pin,eq⟩ := left.has hp slots
  refine ⟨i,slots p,pin,?_⟩
  by_cases hit : p∈UpperChain (S∪R∪U)
  · obtain ⟨j,high,pos⟩ := right.has hit (added slots A)
    exact .inr ⟨hit,j,high,by rw [pos,eq]⟩
  exact .inl ⟨hit,(right.miss hit _).trans eq⟩

theorem OnPath.advance (old : OnPath h x y l r slots S R U)
    (subset : T⊆S)
    (lower : ∀p∈T,p∈UpperChain (S∪R) → ∀i∈slots p, Pin h x p l i → Pin k x' p l i)
    (upper : ∀p∈T,p∈UpperChain (S∪R∪U) → ∀j∈slots p, Pin h y p r j → Pin k y' p r j)
    (left : Added k x' l A (newlyVisible (S∪R) (T∪R)))
    (right : Added k y' r B (newlyVisible (S∪R∪U) (T∪R∪U))) :
    OnPath k x' y' l r (added (added slots A) B) T R U := by
  intro p hp hit
  have rise (i tail) (pin : Pin k x' p l i)
      (pos : added slots A p=i::tail) (absent : p∉UpperChain (S∪R∪U)) :
      AtLevel k x' y' l r (added (added slots A) B) p (UpperChain (T∪R∪U)) := by
    refine ⟨i,tail,pin,?_⟩
    by_cases now : p∈UpperChain (T∪R∪U)
    · have news : p∈newlyVisible (S∪R∪U) (T∪R∪U) :=
        List.mem_filter.mpr ⟨now,decide_eq_true absent⟩
      obtain ⟨j,head_,eq⟩ := right.has news (added slots A)
      exact .inr ⟨now,j,head_,by rw [eq,pos]⟩
    exact .inl ⟨now,(right.miss (fun seen => now (List.mem_filter.mp seen).1) _).trans pos⟩
  by_cases was : p∈UpperChain (S∪R)
  · have fixed := left.miss (p:=p) (fun m => (of_decide_eq_true (List.mem_filter.mp m).2) was) slots
    obtain ⟨i,tail,pin,⟨absent,pos⟩|⟨seen,j,head_,pos⟩⟩ := old p (subset hp) was
    · exact rise i tail (lower p hp was _ (by simp [pos]) pin) (fixed.trans pos) absent
    have next : p∈UpperChain (T∪R∪U) := mem_upperChain.mpr (mem_vertexFinset.mp
      (visible_in_child (Finset.union_subset_union (Finset.union_subset_union subset
        (Finset.Subset.refl _)) (Finset.Subset.refl _))
        (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
        (mem_vertexFinset.mpr (mem_upperChain.mp seen))))
    have kept := right.miss (p:=p) (fun m => (of_decide_eq_true (List.mem_filter.mp m).2) seen) (added slots A)
    exact ⟨i,tail,lower p hp was _ (by simp [pos]) pin,
      .inr ⟨next,j,upper p hp seen _ (by simp [pos]) head_,kept.trans (fixed.trans pos)⟩⟩
  obtain ⟨i,pin,pos⟩ := left.has (p:=p) (List.mem_filter.mpr ⟨hit,decide_eq_true was⟩) slots
  apply rise i (slots p) pin pos
  intro seen
  exact was (mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child Finset.subset_union_left (Finset.mem_union_left R (subset hp))
      (mem_vertexFinset.mpr (mem_upperChain.mp seen)))))

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
