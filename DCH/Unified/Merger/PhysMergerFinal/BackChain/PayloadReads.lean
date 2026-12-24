module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SlabPayload
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine HeapFrame
open TieBookWrapper (Heap)
open SymbolicCreate
open scoped Classical

/-- Persistent rows read by a shortcut or symbolic coordinate. The pointers
come from the stored row and the coordinate determines the fields read. -/
def pointerRows (h : Heap) (i : ℕ) (fields : List (Fin 10)) : Finset ℕ :=
  match h.lookup i with
  | none => ∅
  | some row => (fields.filterMap fun j => match row j with
    | .ptr a => some a
    | _ => none).toFinset

theorem mem_pointerRows {h : Heap} {i a : ℕ} {j : Fin 10} {row : TieBookWrapper.Row}
    {js : List (Fin 10)} (lk : h.lookup i = some row) (m : j ∈ js) (eq : row j = .ptr a) :
    a ∈ pointerRows h i js := by
  rw [pointerRows,lk]
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨j,m,by simp [eq]⟩)

def shortcutRows (h : Heap) (i : ℕ) : Finset ℕ := insert i (pointerRows h i [0,1])

def coordinateRows (h : Heap) (i : ℕ) (x : SymX) : Finset ℕ :=
  insert i (pointerRows h i (match x with | .point _ => [1] | .meet .. => [1,2,3,4]))

theorem point_frame {h g : Heap} {i : ℕ} {p : PerturbCmp.TaggedPoint}
    (a : TaggedPointRow h i p) (keep : g.lookup i = h.lookup i) : TaggedPointRow g i p := by
  obtain ⟨row,lk,x,y,z⟩ := a
  exact ⟨row,keep.trans lk,x,y,z⟩

theorem shortcut_frame {h g : Heap} {i : ℕ} {c : SymShortcut}
    (a : SymShortcutRow h i c) (keep : Agrees h g (shortcutRows h i)) : SymShortcutRow g i c := by
  obtain ⟨r,l,k,lk,lo,hi,left,right⟩ := a
  exact ⟨r,l,k,(keep i (Finset.mem_insert_self ..)).trans lk,lo,hi,
    point_frame left (keep l (Finset.mem_insert_of_mem (mem_pointerRows lk (by simp) lo))),
    point_frame right (keep k (Finset.mem_insert_of_mem (mem_pointerRows lk (by simp) hi)))⟩

theorem coordinate_frame {h g : Heap} {i : ℕ} {x : SymX}
    (a : SymXRow h i x) (keep : Agrees h g (coordinateRows h i x)) : SymXRow g i x := by
  cases x with
  | point p =>
    obtain ⟨r,k,lk,tag,ptr,point⟩ := a
    exact ⟨r,k,(keep i (Finset.mem_insert_self ..)).trans lk,tag,ptr,
      point_frame point (keep k (Finset.mem_insert_of_mem (mem_pointerRows lk (by simp) ptr)))⟩
  | meet p q r s =>
    obtain ⟨row,k,l,m,n,lk,tag,p1,p2,p3,p4,c1,c2,c3,c4⟩ := a
    exact ⟨row,k,l,m,n,(keep i (Finset.mem_insert_self ..)).trans lk,tag,p1,p2,p3,p4,
      point_frame c1 (keep k (Finset.mem_insert_of_mem (mem_pointerRows lk (by simp) p1))),
      point_frame c2 (keep l (Finset.mem_insert_of_mem (mem_pointerRows lk (by simp) p2))),
      point_frame c3 (keep m (Finset.mem_insert_of_mem (mem_pointerRows lk (by simp) p3))),
      point_frame c4 (keep n (Finset.mem_insert_of_mem (mem_pointerRows lk (by simp) p4)))⟩

end DCH.Unified.Merger.PhysMergerFinal.BackChain
