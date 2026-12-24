module

public import DCH.Unified.Merger.PhysMergerWindow.Renewal
public import DCH.Unified.Merger.PhysMergerImpl.Tapes
import all DCH.Unified.Merger.PhysMergerImpl.Tapes
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Tape
open SymbolicCreate

theorem Slice.mono {g f : Rows 10} {a b : Word} {xs : List TaggedPoint}
    (s : Slice g a b xs) (inc : HeapSub g f) : Slice f a b xs := by
  obtain ⟨⟨xs,path,cells,rfl⟩⟩ := s
  exact ⟨xs,path.mono inc,fun x m => (cells x m).mono inc,rfl⟩

theorem transfer {f g h k : Rows 10} {x y z : Renew.Port} {d : Fin CreateRegs → Word}
    {w : Renew.Window} (a : Fenced x y z d f w g)
    (kd : k.Disjoint (f ∪ h)) (hf : h.Disjoint f) :
    Fenced x y z d (k ∪ (f ∪ h)) w (g ∪ (h ∪ k)) := by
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
    markers.mono inc,vertices.mono inc,Phase.bands_extend bands inc⟩


end Tape

end DCH.Unified.Merger.PhysMergerWindow
