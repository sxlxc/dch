module

public import DCH.Unified.Merger.SiteWorklist.Blocks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open DCH.Merger DCH.Merger.Overlay Set
namespace Atlas

variable {S T U V : Finset Point} {H K : Finset Shortcut}
  {d : Atlas S T H} {e : Atlas T S K} {xs ys a b : List Site} {l r : ℝ}

/-- Spatial order of the input intervals, independently of the order
in which the two archives are traversed. -/
inductive Layout (d : Atlas S T H) (e : Atlas T S K) (U V : Finset Point) :
    ℝ → ℝ → List Site → List Site → Prop
  | nil (l : ℝ) : Layout d e U V l l [] []
  | front {x xs ys r} (piece : d.Block U x)
      (tail : Layout d e U V (d.right x).point.1 r xs ys) :
      Layout d e U V (d.left x).point.1 r (x::xs) ys
  | back {y xs ys r} (piece : e.Block V y)
      (tail : Layout d e U V (e.right y).point.1 r xs ys) :
      Layout d e U V (e.left y).point.1 r xs (y::ys)

/-- A decoding of both actual archives with one slab witness per leaf. -/
inductive Published (d : Atlas S T H) (e : Atlas T S K) :
    List Site → List Site → List (CertifiedPiece S T H K) → Prop
  | nil : Published d e [] [] []
  | front {u a b ps qs}
      (one : List.Forall₂ (fun y z => ∃ w, z = CertifiedPiece.forward (d.left y) (d.right y) w) u ps)
      (tail : Published d e a b qs) : Published d e (u++a) b (ps++qs)
  | back {u a b ps qs}
      (one : List.Forall₂ (fun y z => ∃ w, z = CertifiedPiece.backward (e.left y) (e.right y) w) u ps)
      (tail : Published d e a b qs) : Published d e a (b++u) (ps++qs)

theorem Layout.decode {h k : Rows 10} {m n}
    (plan : Layout d e U V l r xs ys)
    (one : d.Environment U h) (two : e.Environment V k)
    (forward : Refinement h xs a m) (reverse : Refinement k ys.reverse b n) :
    (∃ ps, Published d e a b ps ∧ CertifiedPiece.Tiles l r ps) ∧
    (l < r → ∀ z : Point, z.1 ∈ Icc l r → z ∈ upperHull S → z ∈ upperHull T →
      z ∈ d.events a ++ e.events b) := by
  induction plan generalizing a b m n with
  | nil =>
    cases forward;cases reverse
    exact ⟨⟨[],.nil,rfl⟩,fun h => (lt_irrefl _ h).elim⟩
  | @front x xs ys r piece _ ih =>
    obtain ⟨u,a,i,j,rfl,run,rest,_⟩ := forward.partition [x] xs rfl
    obtain ⟨tile,exact_⟩ := block_runs one piece run
    obtain ⟨ps,cov,pub⟩ := toPieces (K:=K) tile
    obtain ⟨⟨qs,done,cover⟩,next⟩ := ih rest reverse
    refine ⟨⟨_,.front pub done,cov.append cover⟩,?_⟩
    intro _ z col p q
    rw [events_append,List.append_assoc,List.mem_append]
    by_cases test : z.1 ≤ (d.right x).point.1
    · exact .inl (exact_ z ⟨col.1,test⟩ p q)
    exact .inr (next ((not_le.mp test).trans_le col.2) z ⟨(not_le.mp test).le,col.2⟩ p q)
  | @back y xs ys r piece _ ih =>
    obtain ⟨b,u,i,j,rfl,rest,run,_⟩ := reverse.partition ys.reverse [y] (List.reverse_cons ..)
    obtain ⟨tile,exact_⟩ := block_runs two piece run
    obtain ⟨ps,cov,pub⟩ := toReverse (K:=H) tile
    obtain ⟨⟨qs,done,cover⟩,next⟩ := ih forward rest
    refine ⟨⟨_,.back pub done,cov.append cover⟩,?_⟩
    intro _ z col p q
    rw [events_append,←List.append_assoc,List.mem_append]
    by_cases test : z.1 ≤ (e.right y).point.1
    · exact .inr (exact_ z ⟨col.1,test⟩ q p)
    exact .inl (next ((not_le.mp test).trans_le col.2) z ⟨(not_le.mp test).le,col.2⟩ p q)

end Atlas

end DCH.Unified.Merger.SiteWorklist
