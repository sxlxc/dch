module
public import DCH.Unified.Merger.DisjointCoreWindow.SplicedTagged
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open FingerTree24Mut (Step)
namespace CutList

def rootField (d : Bool) : Fin 10 := if d then 7 else 6

def bypass (h : Heap) (from_ : ℕ) (field : Fin 10) (i : ℕ) (tail : Word) :=
  (updField h (some from_) field tail).erase i

variable {s : Store R_win 10} {h f : Heap} {i from_ : ℕ} {field : Fin 10} {tail : Word}
  {row old : Row}

theorem dangling_after_erase (ne : from_ ≠ i) (rd : h.lookup from_ = some old)
    (link : old field = .ptr i) :
    (h.erase i).lookup from_ = some old ∧ old field = .ptr i ∧ i ∉ h.erase i :=
  ⟨(Finmap.lookup_erase_ne ne).trans rd,link,by simp⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
