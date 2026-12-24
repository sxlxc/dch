module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStored
import Mathlib.Tactic

/-! Decoding a single neighbor for a shallow edit takes one comparison. The old physical marker and the locator address remain available in registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

def peelAt (east : Bool) : Micro :=
  let src : Fin 10 := if east then 1 else 3
  let dst : Fin 16 := if east then 3 else 2
  let saved : Fin 16 := if east then 7 else 6
  .seqList [.read 0 src dst, .read 0 7 4, .const 1 5, .read dst 7 saved,
    .ifEq saved 5 (.write dst 7 4) .skip]

def without (D : ℕ → Prop) (i : ℕ) (j : ℕ) := D j ∧ j ≠ i

variable {D : ℕ → Prop} {east : Bool}

theorem unmaskAt (mask : Packed D h g) (rd : h.lookup i = some row) :
    Packed (without D i) h (g.insert i row) := by
  refine ⟨fun j => ?_⟩
  by_cases e : j = i
  · subst j
    simp [rd,compress,without]
  rw [Finmap.lookup_insert_of_ne _ e,mask.lookup]
  congr 1
  funext z
  simp [compress,without,e]

def located (east : Bool) (s : Mem) (i : ℕ) (w : Word) :=
  s.reg (if east then 3 else 2) = .ptr i ∧ s.reg (if east then 7 else 6) = w

def intact (east : Bool) (s t : Mem) := ∀ j : Fin 16,
  j ≠ (if east then 3 else 2) → j ≠ (if east then 7 else 6) → j ≠ 4 → j ≠ 5 → t.reg j = s.reg j

theorem peelAt_exec {center : Row} (mask : Packed D h g)
    (sp : Split s.heap g f) (ptr : s.reg 0 = .ptr v.addr)
    (mid : h.lookup v.addr = some center) (off : ¬D v.addr)
    (adj : center (if east then 1 else 3) = .ptr i)
    (rd : h.lookup i = some row) (clean : row 7 ≠ .scalar 1)
    (owner : D i → center 7 = row 7) :
    ∃ t k, (peelAt east).exec s = some t ∧ Split t.heap k f ∧ Packed (without D i) h k ∧
      intact east s t ∧ located east t i (compress D i row 7) := by
  have src := sp.read ((mask.keep off).trans mid)
  have dst := sp.read (mask.read rd)
  let mark := compress D i row 7
  let y := (((s.put (if east then 3 else 2) (.ptr i)).put 4 (center 7)).put 5 (.scalar 1)).put
    (if east then 7 else 6) mark
  have rest : intact east s y := by
    intro j a b c d
    simp [y,Store.put,a,b,c,d]
  have seen : located east y i mark := by
    cases east <;> simp +decide [y,located,Store.put]
  have take : (peelAt east).exec s = some
      (if D i then {y with heap := s.heap.insert i row} else y) := by
    by_cases yes : D i
    · have eq : Function.update (compress D i row) 7 (center 7) = row := by
        simp [compress,yes,owner yes]
      cases east <;> simp at adj <;> simp +decide [peelAt,Step.seqList,Step.exec,ptr,src,dst,
        Store.put,adj,y,yes,mark,compress_mark yes,eq]
    · have keep := compress_keep (D:=D) (row:=row) yes
      cases east <;> simp at adj <;> simp +decide [peelAt,Step.seqList,Step.exec,ptr,src,dst,
        Store.put,adj,y,yes,mark,keep,clean]
  by_cases yes : D i
  · rw [ite_eq_left yes] at take
    exact ⟨_,_,take,sp.insert (sp.sep i (Finmap.mem_of_lookup_eq_some (mask.read rd))) row,
      unmaskAt mask rd,rest,seen⟩
  rw [ite_eq_right yes] at take
  refine ⟨_,_,take,sp,mask.change ?_,rest,seen⟩
  intro j _
  exact ⟨fun m => ⟨m,fun eq => yes (eq ▸ m)⟩,And.left⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
