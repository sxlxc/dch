module

public import DCH.Hull.ChartSlotTranslate
import Mathlib.Tactic

/-! One logical field resides either in the primary row or in the row
named by its field four. A single physical field write implements the
corresponding logical change and leaves the arena spine intact. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {m k frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ} {a b : ℕ} {v : Primary.Record}

def target (a b : ℕ) (f : Field) := if f.val<4 then a else b

theorem access (pair : Pair m a b v) (eq : a≠b) (f : Field) :
    ∃r,m.lookup (target a b f)=some r ∧ r (field f)=v f ∧
    ∀w,Pair (m.insert (target a b f) (Function.update r (field f) w)) a b
      (Function.update v f w) := by
  by_cases lo : f.val<4
  · obtain ⟨u,h,l⟩ := pair.low
    rw [target,ite_eq_left lo]
    refine ⟨_,h,?_,fun w => ⟨⟨_,Finmap.lookup_insert _,?_⟩,
      (show At _ b (upper (Function.update v f w)) from ?_)⟩⟩
    · fin_cases f <;> first | exact l 0 | exact l 1 | exact l 2 | exact l 3 | contradiction
    · intro i
      fin_cases f <;> first | contradiction | (fin_cases i <;> first | rfl | exact l 0 | exact l 1 | exact l 2 | exact l 3 | exact l 4)
    · have un : upper (Function.update v f w)=upper v := by fin_cases f <;> first | rfl | contradiction
      rw [un];exact pair.high.move (Finmap.lookup_insert_of_ne _ eq.symm)
  · obtain ⟨u,h,g⟩ := pair.high
    rw [target,ite_eq_right lo]
    refine ⟨_,h,?_,fun w => ⟨?_,⟨_,Finmap.lookup_insert _,?_⟩⟩⟩
    · fin_cases f <;> first | exact g 0 | exact g 1 | exact g 2 | exact g 3 | exact g 4 | contradiction
    · have un : lower (Function.update v f w) b=lower v b := by fin_cases f <;> first | rfl | contradiction
      rw [un];exact pair.low.move (Finmap.lookup_insert_of_ne _ eq)
    · intro i
      fin_cases f <;> first | contradiction | (fin_cases i <;> first | rfl | exact g 0 | exact g 1 | exact g 2 | exact g 3 | exact g 4)

theorem logical (packed_ : Packed H m mate) (rd : H.lookup a=some v) (f : Field) :
    ∃r,m.lookup (target a (mate a) f)=some r ∧ r (field f)=v f ∧
    ∀w,let k := m.insert (target a (mate a) f) (Function.update r (field f) w)
       Blocks.Rewrite m k [a,mate a] ∧ Packed (H.insert a (Function.update v f w)) k mate := by
  have live := Finmap.mem_of_lookup_eq_some rd
  obtain ⟨r,hit,value,change⟩ := access (packed_.at_ _ _ rd) (packed_.separate live live) f
  refine ⟨r,hit,value,fun w => ?_⟩
  have other : (5:Fin 6)≠field f := by
    fin_cases f <;> decide
  have edit := Blocks.Rewrite.patch hit (Function.update_of_ne other w r)
  have both : Blocks.Rewrite m (m.insert (target a (mate a) f)
      (Function.update r (field f) w)) [a,mate a] := by
    refine ⟨edit.keys,fun i no => edit.outside i ?_,edit.release⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    unfold target;split <;> simp [no]
  exact ⟨both,packed_.patch live both (change w)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
