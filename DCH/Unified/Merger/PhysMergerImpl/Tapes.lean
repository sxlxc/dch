module

public import DCH.Unified.Merger.PhysMergerImpl.Reestablish
public import DCH.Unified.Merger.MergerBands.Pair
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Phase
open SymbolicApply SplitterIO MergerCharges
open Splitter (physSplitter values firstPtr)
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
open Color (port)


open MergerBands SymbolicCreate

private theorem selections_extend {f g : Rows 10} {p lo hi ds}
    (a : Gaps.Selections f lo p hi ds) (inc : HeapSub f g) : Gaps.Selections g lo p hi ds := by
  induction a with
  | nil => exact .nil _
  | step lk l r x y _ ih => exact .step (inc _ _ lk) l r (x.mono inc) (y.mono inc) ih

private theorem bands_extend {f g : Rows 10} {p ds}
    (a : Gaps.Bands f p ds) (inc : HeapSub f g) : Gaps.Bands g p ds := by
  induction a with
  | nil => exact .nil
  | step lk l r x y items _ ih =>
    exact .step (inc _ _ lk) l r (x.mono inc) (y.mono inc)
      (selections_extend items inc) ih

theorem transfer {f g h k : Rows 10} {x y z : Renew.Port} {d : Fin CreateRegs → Word}
    {w : Renew.Window} (a : Renew.Local x y z d f w g)
    (kd : k.Disjoint (f ∪ h)) (hf : h.Disjoint f) :
    Renew.Local x y z d (k ∪ (f ∪ h)) w (g ∪ (h ∪ k)) := by
  obtain ⟨⟨old,ads,eq,sep,keys,nd,len,sp,ptr,guards⟩,markers,vertices,bands⟩ := a
  have order : k ∪ (f ∪ h) = old ∪ (g ∪ (h ∪ k)) := by
    rw [rows_union_comm kd,eq,rows_union_assoc,rows_union_assoc]
  have df := rows_disjoint_comm (rows_disjoint_union_right.mp kd).1
  rw [eq,rows_disjoint_union_left] at df
  have away := rows_disjoint_comm hf
  rw [eq,rows_disjoint_union_left] at away
  have inc : HeapSub g (g ∪ (h ∪ k)) := heapSub_union_left _ _
  exact ⟨⟨old,ads,order,rows_disjoint_union_right.mpr
      ⟨sep,rows_disjoint_union_right.mpr ⟨away.1,df.1⟩⟩,keys,nd,len,sp,ptr,
      guards.mono inc (HeapSub.refl _)⟩,
    markers.mono inc,vertices.mono inc,bands_extend bands inc⟩

end Phase

end DCH.Unified.Merger.PhysMergerImpl
