module

public import DCH.Merger.Machine.ScanPivotDynamicEdge
import Mathlib.Tactic

/-! Trim an inverted splitter by repeated paid endpoint tests and deque updates. The remaining layout is indexed by exactly the slice returned by trimSlice. -/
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

inductive Trim (heap : Storage) (dir : TrimSide) (cut : ℝ) :
    Tower Ptr 0 → Tower Ptr 0 → ℕ → Prop
  | empty {tree} (nil : edge (direction dir) tree=none) : Trim heap dir cut tree tree 1
  | keep {tree u v} (seen : edge (direction dir) tree=some (.cell u))
      (load : decode heap u=some v) (yes : dir.ok cut v.point.1) : Trim heap dir cut tree tree 1
  | pop {tree u v out k} (seen : edge (direction dir) tree=some (.cell u))
      (load : decode heap u=some v) (no : ¬dir.ok cut v.point.1)
      (rest : Trim heap dir cut (peel (direction dir) tree).1 out k) :
      Trim heap dir cut tree out (1+(peel (direction dir) tree).2.2+k)

theorem trim (dir : TrimSide) (cut : ℝ) {sl : Slice (SiteInput S)}
    {xs : List ℕ} {tree : Tower Ptr 0}
    (win : Window heap loc sl xs) (seq : items tree=xs.map Ptr.cell) :
    let r := trimSlice dir cut sl
    ∃ys out fee,Trim heap dir cut tree out fee ∧ Window heap loc r.1 ys ∧
      items out=ys.map Ptr.cell ∧ fee+Dynamic.bank out≤Dynamic.bank tree+5*r.2 := by
  rw [trimSlice]
  split
  next ne =>
    obtain ⟨u,ys,eq,read,tail⟩ := expose dir win ne
    have ord : items tree=flank dir (Ptr.cell u) (ys.map Ptr.cell) := by
      rw [seq,eq]
      cases dir <;> simp [flank]
    obtain ⟨head,rest,paid⟩ := pop_ok ord
    split
    next keep =>
      exact ⟨xs,tree,_,.keep head read keep,win,seq,by dsimp only;omega⟩
    next drop =>
      obtain ⟨_,_,_,run,after,order,fee⟩ := trim dir cut tail rest
      exact ⟨_,_,_,.pop head read drop run,after,order,by dsimp only;omega⟩
  next empty =>
    have nil : items tree=[] := by
      rw [seq,List.length_eq_zero_iff.mp (show xs.length=0 by rw [win.length];omega)]
      rfl
    have edge_ : edge (direction dir) tree=none := by
      rw [edge_spec,←List.head?_map]
      cases dir with
      | low => exact congrArg List.head? nil
      | high =>
        rw [direction,show Dynamic.view true tree=_ from view_flip false tree,List.map_reverse]
        change (items tree).reverse.head?=none
        rw [nil];rfl
    exact ⟨xs,tree,1,.empty edge_,win,seq,by dsimp only;omega⟩
termination_by sl.size
decreasing_by have := dir.shorten_size sl (by assumption);omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
