module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenConnect
import Mathlib.Tactic

/-! Extract the two direction walks and the complete spine order from a book. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

open ArchivePath (Walk)
open SpineCore
theorem prev {ls : List ℕ} (a : Walk h 0 ls.reverse) :
    Normal.Predecessors h .nil ls := by
  suffices ∀ rest : List ℕ, Walk h 0 (ls.reverse ++ rest) →
      Normal.Predecessors h (front rest) ls from this [] (by simpa using a)
  clear a
  induction ls with
  | nil => exact fun _ _ => trivial
  | cons x xs ih =>
    intro rest seq
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at seq
    exact ⟨seq.head, ih (x::rest) seq⟩

theorem behind (path : TwoPhaseEngine.Links g (zs.reverse ++ ys)) :
    Walk g 7 (zs.map SiteData.addr) := by
  induction zs generalizing ys with
  | nil => trivial
  | cons z zs ih =>
    have step : (z :: zs).reverse ++ ys = zs.reverse ++ z :: ys := by simp
    obtain ⟨row,rd,prior,_⟩ := path zs.reverse z ys step
    refine ⟨⟨row,rd,?_⟩,ih (ys:=z::ys) (step ▸ path)⟩
    rwa [front,List.head?_map,←List.getLast?_reverse]

theorem Book.line (a : Book h xs ys zs) :
    Extract.line h (zs.map SiteData.addr) := by
  have li : TwoPhaseEngine.Links h zs := a.spine
  refine ⟨spine_walk (pre:=[]) li,?_⟩
  rw [←List.map_reverse]
  exact behind (ys:=[]) (by simpa using li)

theorem Book.lists (a : Book h xs ys zs) :
    (Normal.Predecessors h .nil (xs.map SiteData.addr) ∧ Walk h 1 (xs.map SiteData.addr)) ∧
    (Normal.Predecessors h .nil (ys.map SiteData.addr) ∧ Walk h 1 (ys.map SiteData.addr)) :=

  ⟨a.sta.walk (xs:=[]) (ys:=xs) rfl,a.edit.walk (xs:=[]) (ys:=ys) rfl⟩

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
