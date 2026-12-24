module

public import DCH.Hull.ChartSlotCompanionPair
import Mathlib.Tactic

/-! The last four logical fields occupy the companion's first four words. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

def field (f : Fin 11) : Fin 9 :=
  ⟨if f.val<7 then f.val else f.val-7,by split <;> omega⟩

variable {f : Fin 11}

theorem high_get (v : Fields) (i : ℕ) (w : Word) {f : Fin 11} (g : ¬f.val<7) :
    highPart v i w (field f)=v f := by
  fin_cases f <;> first | rfl | contradiction

theorem high_put (v : Fields) (i : ℕ) (w t : Word) {f : Fin 11} (g : ¬f.val<7) :
    Function.update (highPart v i w) (field f) t=highPart (Function.update v f t) i w := by
  fin_cases f <;> first | contradiction | funext j; fin_cases j <;> rfl

theorem mask_same (v : Fields) (i j : ℕ) (t : Word) {f : Fin 11} (g : ¬f.val<7) :
    mask (Function.update v f t) i j=mask v i j := by
  fin_cases f <;> first | contradiction | funext j; fin_cases j <;> rfl

theorem Layout.update_high (ok : Layout H h z w xs) (rd : H.lookup i=some v)
    (here : h.lookup i=some (mask v z b)) (other : h.lookup b=some (highPart v i t))
    (pair : (i,b)∈xs) (value : Word) (g : ¬f.val<7) :
    Layout (H.insert i (Function.update v f value))
      (h.insert b (Function.update (highPart v i t) (field f) value)) z w xs := by
  have in_ := Finmap.mem_of_lookup_eq_some rd
  have miss := (ok.apart _ _ pair).2.2
  have ne : i≠b := fun e => miss (e ▸ in_)
  rw [high_put _ _ _ _ g]
  refine ok.update in_ (.split (b:=b) (w:=t) ?_ (Finmap.lookup_insert _) pair)
    (fun _ m => Finmap.mem_insert.mpr (.inr m))
    (fun _ hi _ => Finmap.lookup_insert_of_ne _ (fun e => miss (e ▸ hi))) ?_ ?_
  · rw [mask_same _ _ _ _ g]
    exact (Finmap.lookup_insert_of_ne _ ne).trans here
  · intro j a mem diff
    exact Finmap.lookup_insert_of_ne _ (fun eq => diff (ok.distinct (eq ▸ mem) pair))
  intro a mem r read
  by_cases eq : a=b
  · subst a
    obtain rfl := Option.some.inj (other.symm.trans read)
    exact ⟨_,Finmap.lookup_insert _,rfl,rfl⟩
  exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans read,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
