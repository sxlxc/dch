module

public import DCH.Hull.ChartSlotCompanionHold
import Mathlib.Tactic

/-! Accept another public point argument at the packed call boundary. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open Reserve (Sealed high)
open Protection (Guard data)
variable {tm time peak used quota : ℕ} {a c : Raw R} {s u : Wide R}
  {m n : Reserve9.Host R} {P : Code R} {f g : Names}

variable {e t : Packed R} {back : Names} {frame area : Rows 6} {mate : ℕ → ℕ}

theorem Reserved.put (ok : Reserved h a m tm used) (x : Fin R) (hi : i∈h.keys) :
    Reserved h (a.put x (.ptr i)) (m.put (Arena.port x) (.ptr i)) tm used := by
  obtain ⟨b,old⟩ := ok.current
  have low : i<high h := Reserve.lt hi
  have away : i∉({high h} : Finset ℕ) := by simp [low.ne]
  refine ⟨⟨b,old.shape,?_,?_,?_,?_⟩,ok.fee,(ok.safe.put ((Protection.ptr_avoids ..).mpr away)).1,
    ok.sealed.put _ (by intro j e;cases Word.ptr.inj e;simpa using ok.existing hi),ok.existing⟩
  · intro j
    by_cases eq : j=x
    · subst j;simp [Store.put]
    simp [Store.put,Function.update_of_ne eq,old.ports,
      Function.update_of_ne (show Arena.port j≠Arena.port x from
        fun e => eq (Fin.castAdd_inj.mp e))]
  · exact (Function.update_of_ne (Arena.port_ne x 0).symm ..).trans old.hi
  · exact (Function.update_of_ne (Arena.port_ne x 1).symm ..).trans old.free
  · exact (Function.update_of_ne (Arena.port_ne x 3).symm ..).trans old.nil_

theorem Hold.put (old : Hold h a s tm used f m H z xs) (x : Fin R) (hi : i∈h.keys) :
    Hold h (a.put x (.ptr i)) (s.put (pin x) (.ptr i)) tm used f
      (m.put (Arena.port x) (.ptr i)) H z xs := by
  refine ⟨old.raw.put x hi,old.represented,?_,old.held,old.len,
    old.live.set _ (by intro j e;cases Word.ptr.inj e;exact old.old hi)⟩
  have view := old.layout.put (Arena.port x) (.ptr i)
  simpa only [Store.put,row_update,pin,word,old.held _ hi] using view

structure Open (h : Rows 9) (a : Raw R) (tm used : ℕ) (e : Packed R)
    (area frame : Rows 6) (k : Rows 9) (mate : ℕ → ℕ) where
  src : Wide R
  names : Names
  backing : Reserve9.Host R
  high_ : Rows 11
  tag_ : ℕ
  links : Links
  translator : Names
  internal : Hold h a src tm used names backing high_ tag_ links
  image : Embeds translator ∅ src.heap k
  fields : Lift.View k (HeapFrame.row translator src.reg) e area frame mate
  fixed : ∀i∈h.keys,translator i=i

def Open.put (st : Open h a tm used e area frame k mate) (x : Fin R) (hi : i∈h.keys) :
    Open h (a.put x (.ptr i)) tm used (e.put (Lift.reg (pin x)) (.ptr i)) area frame k mate where
  src := st.src.put (pin x) (.ptr i)
  names := st.names
  backing := st.backing.put (Arena.port x) (.ptr i)
  high_ := st.high_
  tag_ := st.tag_
  links := st.links
  translator := st.translator
  internal := st.internal.put x hi
  image := st.image
  fields := by
    refine ⟨st.fields.union,st.fields.disjoint,?_,st.fields.heap,?_⟩
    · simpa [Store.put,Function.update_of_ne (Lift.head_ne _).symm] using st.fields.release
    · have out := ports_put st.fields.ports (pin x) (.ptr i)
      simpa only [Store.put,row_update,word,st.fixed _ hi] using out
  fixed := st.fixed

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
