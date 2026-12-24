module

public import DCH.Hull.ChartBucketCarryRoute
import Mathlib.Tactic

/-! Release the hidden address barrier after the ascent. No queue
cell, cut, historical key or point reached from the returned log can
alias that barrier. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

open PageKeyMachine (PointAt KeyAt CutAt)
variable {h : Rows 6} {a j : ℕ} {fb : Row}

theorem preserve_row {v : Fin 4→Word} (hit : (Arena.project h).lookup j=some v)
    (away : j≠a) : (Arena.project (h.erase a)).lookup j=some v := by
  rw [Arena.project_lookup,Finmap.lookup_erase_ne away,←Arena.project_lookup]
  exact hit

theorem outside_row {v : Fin 4→Word} (live : Anchor.Held a h) (hit : (Arena.project h).lookup j=some v) :
    Anchor.Free a v := by
  obtain ⟨row,rd,rfl⟩ := LeafPage.Numeric.physical hit
  exact fun i => live.free _ _ rd (Fin.castAdd 2 i)

theorem keep_point {p} (pt : PointAt (Arena.project h) j p) (away : j≠a) :
    PointAt (Arena.project (h.erase a)) j p := by
  obtain ⟨row,rd,rest⟩ := pt
  exact ⟨row,preserve_row rd away,rest⟩

theorem keep_key {p} (live : Anchor.Held a h) (pt : KeyAt (Arena.project h) fb j p) (away : j≠a) :
    KeyAt (Arena.project (h.erase a)) fb j p := by
  obtain ⟨l,r,rd,x,y⟩ := pt
  have left : Word.ptr l≠.ptr a := outside_row live rd 1
  have right : Word.ptr r≠.ptr a := outside_row live rd 2
  exact ⟨l,r,preserve_row rd away,keep_point x (fun eq => left (congrArg Word.ptr eq)),
    keep_point y (fun eq => right (congrArg Word.ptr eq))⟩

theorem keep_cut {p} (live : Anchor.Held a h) (pt : CutAt (Arena.project h) fb j p) (away : j≠a) :
    CutAt (Arena.project (h.erase a)) fb j p := by
  obtain ⟨l,r,aux,rd,x,y⟩ := pt
  have left : Word.ptr l≠.ptr a := outside_row live rd 1
  have right : Word.ptr r≠.ptr a := outside_row live rd 2
  exact ⟨l,r,aux,preserve_row rd away,keep_key live x (fun eq => left (congrArg Word.ptr eq)),
    keep_key live y (fun eq => right (congrArg Word.ptr eq))⟩

theorem keep_log {page tag w parent xs} (live : Anchor.Held a h) (away : w≠Word.ptr a)
    (raw : Split.Log.Raw page tag h fb w parent xs) :
    Split.Log.Raw page tag (h.erase a) fb w parent xs := by
  induction xs generalizing w parent with
  | nil => exact raw
  | cons ev xs ih =>
    obtain ⟨i,row,b,rfl,rd,l,r,p,edge,key,tail⟩ := raw
    have free := live.free _ _ rd
    have off : b≠a := fun eq => free 3 (edge.trans (congrArg Word.ptr eq))
    have ne : i≠a := fun eq => away (congrArg Word.ptr eq)
    exact ⟨i,row,b,rfl,(Finmap.lookup_erase_ne ne).trans rd,l,r,p,edge,⟨keep_cut live key.1 off,key.2⟩,
      ih (free 2) tail⟩

theorem terms_mono {c k t} (term : Terms c h fb k t) {q} (keep : Preserves h q) : Terms c q fb k t := by
  induction k with
  | zero =>
    obtain ⟨l,seat⟩ := term
    exact ⟨l,seat.mono keep⟩
  | succ k ih =>
    rw [Terms] at term ⊢
    have lift {p} (old : Well k (Terms c h fb k) p) : Well k (Terms c q fb k) p := by
      induction old with
      | tip valid => exact .tip (ih valid)
      | link _ _ l r => exact .link l r
    exact lift term

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
