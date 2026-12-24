module

public import DCH.Unified.Merger.SiteWorklist.Driver
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

theorem Refinement.partition {base : Rows 10} {xs ys : List Site} {bill : ℕ}
    (trace : Refinement base xs ys bill) (l r : List Site) (eq : xs = l ++ r) :
    ∃ a b m n, ys = a++b ∧ Refinement base l a m ∧ Refinement base r b n ∧ bill = m+n := by
  induction trace generalizing l r with
  | done => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨[],[],0,0,rfl,.done,.done,rfl⟩
  | @step x xs kids bands rest bill h more ih =>
    cases l with
    | nil =>
      simp at eq
      subst r
      exact ⟨[],_,0,_,rfl,.done,.step h more,by omega⟩
    | cons y l =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨a,b,m,n,e,u,v,k⟩ := ih (kids++l) r (by simp)
      exact ⟨bands++a,b,_,n,by simp [e],.step h u,v,by omega⟩

open DCH.Merger DCH.Merger.Overlay Set

namespace Atlas

variable {S T U : Finset Point} {H K : Finset Shortcut}
  {d : Atlas S T H} {x : Site} {ys : List Site} {l r : ℝ}

def events (d : Atlas S T H) (ys : List Site) :=
  ((ys.map d.band).flatMap SiteBand.handles).map EdgeEquality.point

@[simp] theorem events_append (d : Atlas S T H) (xs ys : List Site) :
    d.events (xs++ys) = d.events xs ++ d.events ys := by simp [events]

theorem event_sound (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    {z : Point} (mem : z ∈ d.events ys) : z ∈ upperHull S ∧ z ∈ upperHull T := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨e.front,(front_unchanged cuts e.inner).mp e.facing⟩

theorem toPieces (tile : SiteBand.Tiling U l r (ys.map d.band)) :
    ∃ pieces : List (CertifiedPiece S T H K), CertifiedPiece.Tiles l r pieces ∧
      List.Forall₂ (fun y z => ∃ w, z = .forward (d.left y) (d.right y) w) ys pieces := by
  induction ys generalizing l with
  | nil => cases tile;exact ⟨[],rfl,.nil⟩
  | cons y ys ih =>
    rw [List.map_cons] at tile
    cases tile with
    | cons _ sound width rest =>
      obtain ⟨ps,cover,eq⟩ := ih rest
      exact ⟨.forward _ _ sound.1.some::ps,⟨rfl,width,cover⟩,.cons ⟨_,rfl⟩ eq⟩

theorem toReverse (tile : SiteBand.Tiling U l r (ys.map d.band)) :
    ∃ pieces : List (CertifiedPiece T S K H), CertifiedPiece.Tiles l r pieces ∧
      List.Forall₂ (fun y z => ∃ w, z = .backward (d.left y) (d.right y) w) ys pieces := by
  induction ys generalizing l with
  | nil => cases tile;exact ⟨[],rfl,.nil⟩
  | cons y ys ih =>
    rw [List.map_cons] at tile
    cases tile with
    | cons _ sound width rest =>
      obtain ⟨ps,cover,eq⟩ := ih rest
      exact ⟨.backward _ _ sound.1.some::ps,⟨rfl,width,cover⟩,.cons ⟨_,rfl⟩ eq⟩

structure Environment (d : Atlas S T H) (U : Finset Point) (base : Rows 10) : Prop where
  agreement : d.Agreement base
  cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)
  gp : GeneralPosition (S ∪ T : Finset Point)
  dis : Disjoint S T

def Block (d : Atlas S T H) (U : Finset Point) (x : Site) :=
  d.Fits x ∧ RoofSite S T U H (d.left x).point.1 (d.right x).point.1 ∧
    ∀ z ∈ Icc (d.left x).point.1 (d.right x).point.1,
      InnerSpan (UpperChain S) z ∧ InnerSpan (UpperChain T) z

theorem block_runs {base : Rows 10} {bill} (env : d.Environment U base) (bl : d.Block U x)
    (r : Refinement base [x] ys bill) :
    SiteBand.Tiling U (d.left x).point.1 (d.right x).point.1 (ys.map d.band) ∧
    ∀ z : Point, z.1 ∈ Icc (d.left x).point.1 (d.right x).point.1 →
      z ∈ upperHull S → z ∈ upperHull T → z ∈ d.events ys := by
  have tile := tiling env.agreement r (.cons bl.1 (.nil _)) bl.2.1
  exact ⟨tile,fun _ h a b => List.mem_map.mpr ((tile.exact_equalities bl.2.1 bl.1.order.1
    env.cuts env.gp env.dis bl.2.2 h).mpr ⟨a,b⟩)⟩

end Atlas

end DCH.Unified.Merger.SiteWorklist
