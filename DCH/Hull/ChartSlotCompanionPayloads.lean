module

public import DCH.Hull.ChartSlotCompanionRemaining
import Mathlib.Tactic

/-! Read ordinary rows and result registers in the suspended allocator, before restoring its auxiliary links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical


open Merger.Physical (Cell)
open JoinDelete.Physical.ForkPath (Packet Detached)
variable {D : JoinDelete.Physical.Directory} {R i j tm used : ℕ} {h k : Rows 9}
  {a : Raw R} {e : Packed R} {area frame : Rows 6} {mate : ℕ → ℕ}
  {r : Record} {ps : List Point} {w : Word} {p : Point} {cs : List Cell}
variable (st : Open h a tm used e area frame k mate)

def Open.route := st.names.trans st.translator

theorem Open.held (hi : i∈h.keys) : st.route i=i :=
  (congrArg st.translator (st.internal.held _ hi)).trans (st.fixed _ hi)

theorem Open.arg (i : Fin R) :
    e.reg (Lift.reg (pin i))=HeapFrame.word st.route (a.reg i) := by
  obtain ⟨_,view⟩ := st.internal.raw.current
  rw [st.fields.ports,row_apply,pin,st.internal.layout.ports,row_apply,
    view.ports,Open.route,word_trans]

theorem Open.payloads (rd : a.heap.lookup i=some r) :
    ∃t,k.lookup (st.route i)=some t ∧ ∀f : Fin 9,f.val<7 → t f=word st.route (r f) := by
  obtain ⟨_,view⟩ := st.internal.raw.current
  obtain ⟨v,hit,eq⟩ := view.shape.data _ _ rd
  have one := st.internal.represented.localRow _ _ hit

  have low_ : ∃u,st.src.heap.lookup (st.names i)=some u ∧ ∀f : Fin 9,
      f.val<7 → u f=word st.names (r f) := by
    rw [←eq]
    cases st.internal.layout.data.at_ _ _ one with
    | plain data => exact ⟨_,data,fun _ _ => rfl⟩
    | split data =>
      refine ⟨_,data,?_⟩
      intro f lt
      rw [mask,Function.update_of_ne (show f≠8 by omega),
        Function.update_of_ne (show f≠7 by omega)]
      rfl
  obtain ⟨u,col,valid⟩ := low_
  refine ⟨_,st.image.localRow _ _ col,?_⟩
  intro f lt
  rw [row_apply,valid f lt,Open.route,word_trans]

theorem Open.chain (ch : Merger.Physical.Chain a.heap 1 cs) :
    Merger.Physical.Chain k 1 (cs.map (moved st.route)) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨v,rd,b,hd,⟨t,ld,x,y⟩,rest⟩ := ch
    obtain ⟨u,r,eq⟩ := st.payloads rd
    obtain ⟨w,l,base⟩ := st.payloads ld
    refine ⟨u,r,?_,?_,⟨w,l,?_,?_⟩,ih rest⟩
    · rw [eq 0 (by decide),b];rfl
    · rw [eq 1 (by decide),hd];cases cs <;> rfl
    · rw [base 0 (by decide),x];rfl
    · rw [base 1 (by decide),y];rfl

theorem Open.packet (news : Packet D a.heap ps w) :
    Packet (directory st.route D) k ps (word st.route w) := by
  obtain ⟨cs,rfl,thread,points,bases⟩ := news.contents
  refine ⟨cs.map (moved st.route),?_,st.chain thread,?_,?_⟩
  · cases cs <;> rfl
  · rw [List.map_map];exact points
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  exact congrArg st.route (bases _ hx)

include st in
theorem Open.detached (news : Detached D a.heap p i) (owner : D.base p∈h.keys) (slot : i∈h.keys) :
    Detached D k p i := by
  obtain ⟨⟨link,r,rd,x,y⟩,nil_⟩ := news
  obtain ⟨v,lk,ptr⟩ := Option.map_eq_some_iff.mp link
  obtain ⟨t,here,fields⟩ := st.payloads lk
  obtain ⟨b,live,coords⟩ := st.payloads rd
  rw [st.held slot] at here
  rw [st.held owner] at live
  have down : v 5=.nil := by simpa [FingerTree.Code.read,lk] using nil_
  refine ⟨⟨Option.map_eq_some_iff.mpr ⟨t,here,?_⟩,b,live,?_,?_⟩,
    Option.map_eq_some_iff.mpr ⟨t,here,?_⟩⟩
  · rw [fields _ (by decide),ptr,word,st.held owner]
  · rw [coords _ (by decide),x];rfl
  · rw [coords _ (by decide),y];rfl
  · rw [fields _ (by decide),down];rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
