module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDebited
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Deep
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCore
import Mathlib.Tactic

/-! The measured deep program combines with any superficial program, independently of register counts. -/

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

open SpineBack (Output)
variable {R S A B α β : ℕ} {P : Invariant} {depth : Bool}
  {src : R_core ≤ R} {dst : R_core ≤ S}
  {code : Bool → Bool → Routine R 10}

theorem estimates : Estimates := by
  intro root I K u J G b p pkt h g f x y a lo hi vs done_ k₁ k₂ ll rr win s t z r empty
  exact z.price r empty

theorem EditRuns.lift (done_ : EditRuns P depth src A code)
    (wider : R ≤ S) (larger : A ≤ B) :
    EditRuns P depth dst B
      (fun flip side => RegisterMap.program (code flip side) (Fin.castLEEmb wider)) := by
  intro D root I K u k h J G b p xs flip f g x s funds lay ends mask deep edit sp ptr top dir input
  let e := Fin.castLEEmb wider
  obtain ⟨t,v,j,h',w,run,head,rep,res,keep,paid⟩ :=
    done_ (s:=RegisterMap.gather e s) funds lay ends mask deep edit sp ptr top dir input
  have go := RegisterMap.runs _ e s.reg run
  rw [RegisterMap.store_gather] at go
  let r := RegisterMap.store e s.reg t
  have reg (i : Fin R) : r.reg (e i) = t.reg i := RegisterMap.inside ..
  refine ⟨r,v,j,h',w,go.mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ larger) _),
    (reg ⟨9,by have := hregs;omega⟩).trans head,rep,?_,keep,
    paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ larger) _)⟩
  change Output _ _ _ _ _ _ _ t.heap _ _ (r.reg (e ⟨0,by have := hregs;omega⟩))
  rw [reg]
  exact res

/-- A single framed merger for both pivot cases. Both routines retain their
own private registers inside a common bank. -/
def merger_both {deep : Bool → Bool → Routine S 10}
    (shallow : EditRuns P false src A code)
    (hidden : EditRuns P true dst B deep) :
    DCH.Unified.PhysMerger := by
  let width : R_core ≤ max R S := src.trans (le_max_left ..)
  let left := fun i j => RegisterMap.program (code i j) (Fin.castLEEmb (le_max_left R S))
  let right := fun i j => RegisterMap.program (deep i j) (Fin.castLEEmb (le_max_right R S))
  refine TieBookWrapper.physMerger_of_core (core
    (code:=fun d => if d then right else left) (P:=P) (width:=width) (A:=max A B) ?_)
  rintro (_|_)
  · exact shallow.lift (src:=src) (dst:=width) (le_max_left R S) (le_max_left A B)
  exact hidden.lift (src:=dst) (dst:=width) (le_max_right R S) (le_max_right A B)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
