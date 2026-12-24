module

public import DCH.Merger.Machine.ScanPivotDynamicSequence
import Mathlib.Tactic

/-! Removing a prefix or suffix preserves canonical addresses by following the end digits. This strengthens trim to return the very subwindow used by the next step. -/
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

variable {tape : List ℕ} {sl : Slice (SiteInput S)} {tree : Tower Ptr 0}

theorem shortened (dir : TrimSide) (pos : 0<sl.size) (win : Window heap loc sl (segmentOf tape sl))
    {u : ℕ} {ys : List ℕ} (eq : segmentOf tape sl=flank dir u ys) :
    segmentOf tape (dir.shorten sl pos)=ys := by
  cases dir with
  | low =>
    have e : segmentOf tape (TrimSide.low.shorten sl pos)=(segmentOf tape sl).drop 1 := by
      rw [segmentOf,segmentOf,TrimSide.shorten,Slice.sub_size,List.drop_take,List.drop_drop]
      rfl
    rw [e,eq];rfl
  | high =>
    have e : segmentOf tape (TrimSide.high.shorten sl pos)=(segmentOf tape sl).take (sl.size-1) := by
      rw [segmentOf,segmentOf,TrimSide.shorten,Slice.sub_size,List.take_take,Nat.sub_zero,
        Nat.min_eq_left (Nat.sub_le ..)]
      rfl
    rw [e,←win.length,eq,flank,List.length_append,List.length_singleton,Nat.add_sub_cancel,List.take_left]

theorem clipped {sl : Slice (SiteInput S)} {tree : Tower Ptr 0} (dir : TrimSide) (cut : ℝ)
    (win : Window heap loc sl (segmentOf tape sl)) (seq : items tree=(segmentOf tape sl).map Ptr.cell) :
    let r := trimSlice dir cut sl
    ∃out fee,Trim heap dir cut tree out fee ∧ Window heap loc r.1 (segmentOf tape r.1) ∧
      items out=(segmentOf tape r.1).map Ptr.cell ∧ fee+Dynamic.bank out≤Dynamic.bank tree+5*r.2 := by
  rw [trimSlice]
  split
  next ne =>
    obtain ⟨u,ys,eq,read,tail⟩ := expose dir win ne
    obtain rfl := (shortened dir ne win eq).symm
    have ord : items tree=flank dir (Ptr.cell u)
        ((segmentOf tape (dir.shorten sl ne)).map Ptr.cell) := by
      rw [seq,eq]
      cases dir <;> simp [flank]
    obtain ⟨head,rest,paid⟩ := pop_ok ord
    split
    next keep =>
      exact ⟨tree,_,.keep head read keep,win,seq,by dsimp only;omega⟩
    next drop =>
      obtain ⟨_,_,run,after,order,fee⟩ := clipped dir cut tail rest
      exact ⟨_,_,.pop head read drop run,after,order,by dsimp only;omega⟩
  next empty =>
    have nil : items tree=[] := by
      rw [seq,List.length_eq_zero_iff.mp (show (segmentOf tape sl).length=0 by rw [win.length];omega)]
      rfl
    have edge_ : edge (direction dir) tree=none := by
      rw [edge_spec,←List.head?_map]
      cases dir with
      | low => exact congrArg List.head? nil
      | high =>
        rw [direction,show Dynamic.view true tree=_ from view_flip false tree,List.map_reverse]
        change (items tree).reverse.head?=_
        rw [nil];rfl
    exact ⟨tree,1,.empty edge_,win,seq,by dsimp only;omega⟩
termination_by sl.size
decreasing_by have := dir.shorten_size sl (by assumption);omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
