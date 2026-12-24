module

public import DCH.Hull.ChartSlotVerticalMerge
import Mathlib.Tactic

/-! The terminal occurrence and its parent identify the first pending replacement, using only links read from the same descent. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

variable {p : Point} {d : JoinDelete.Physical.Directory} {a slot dir handle : ℕ} {side : Bool}

structure Target (H : Rows 9) (i dir handle : ℕ) (side : Bool) : Prop where
  route : ∃b a slot leaf last,
    FingerTree.Code.read H i 5=some (.ptr slot) ∧
    FingerTree.Code.read H slot 5=some (.ptr last) ∧
    Occurrence H b a slot ∧ Occurrence H b leaf last ∧ Ancestor H a ∧
    FingerTree.Code.read H slot 3=some (.ptr handle) ∧
    FingerTree.Code.read H a 0=some (.ptr dir) ∧
    ∀choice : Bool,FingerTree.Code.read H a (if choice then 4 else 3)=some (.ptr leaf) → choice=side

theorem Sent.fixed (sent : Sent d p H K node i n t) {a : ℕ} {f : Fin 9}
    (hf : f=0 ∨ f=3 ∨ f=5) : FingerTree.Code.read K a f=FingerTree.Code.read H a f := by
  obtain ⟨J,_,_,_,change,_,out,_⟩ := sent.result
  exact (out.cut.fields a f (by omega) (by omega) (.inr (by omega)) (.inr (by omega))).trans
    (change.same a f (by omega))

theorem Sent.edge (sent : Sent d p H K node i n t) {f : Fin 9} (top : Ancestor H a)
    (hf : f=3 ∨ f=4) : FingerTree.Code.read K a f=FingerTree.Code.read H a f := by
  obtain ⟨J,_,_,_,change,_,out,_⟩ := sent.result
  rw [out.cut.fields a f (by omega) (by omega) (.inr (by omega)) (.inr (by omega))]
  rcases change.off a with same|⟨_,_,_,_,path⟩
  · rw [FingerTree.Code.read,same];rfl
  obtain ⟨_,count⟩ := top.count
  have bad := path.origin.1.level
  rw [count] at bad;cases bad

theorem ReturnStack.one (stk : ReturnStack H b node i 1 a slot) :
    FingerTree.Code.read H i 5=some (.ptr slot) ∧ Occurrence H b a slot := by
  cases stk with
  | more _ _ edge _ _ rest =>
    cases rest with
    | here found => exact ⟨edge,found⟩

theorem Target.select (q : Target H i dir handle side)
    (sent : Sent d p H K node i 2 u)
    (waiting : WaitingAt K d p node i 2 t) :
    t.reg 0=.ptr handle ∧ t.reg 9=.ptr dir ∧ isLeft.target t=some (!side) := by
  obtain ⟨b,a,slot,leaf,last,first,second,mid_,bottom,top,locator,owner_,choose⟩ := q.route
  cases waiting with
  | @next _ _ leaf' last' a' slot' choice stk args pick _ =>
    obtain ⟨edge,cell⟩ := stk.one
    rw [sent.fixed (by decide),first] at edge
    have eq := Word.ptr.inj (Option.some.inj edge)
    subst slot'
    have same := Word.ptr.inj (Option.some.inj (cell.level.symm.trans (sent.keeps _ _ _ mid_).level))
    subst a'
    have old := args.below
    rw [sent.fixed (by decide),second] at old
    have id_ := Word.ptr.inj (Option.some.inj old)
    subst last'
    have level := Word.ptr.inj (Option.some.inj (args.source.symm.trans (sent.keeps _ _ _ bottom).level))
    subst leaf'
    obtain ⟨loc,where_,_,_,ptr,root,tag,dir_,_⟩ := args.locator
    rw [sent.fixed (by decide),locator] at tag
    rw [sent.fixed (by decide),owner_] at dir_
    have selected := args.edge
    rw [sent.edge top (by split <;> decide)] at selected
    rw [choose choice selected] at pick
    exact ⟨ptr.trans (Option.some.inj tag).symm,root.trans (Option.some.inj dir_).symm,pick⟩

theorem Target.unique (q : Target H i dir handle side)
    (sent : Sent d p H K node i 2 u)
    (waiting : WaitingAt K d p node i 2 t)
    {dir' handle' : ℕ} {side' : Bool}
    (entry : Site K d p a slot leaf last dir' handle' side' t) :
    dir'=dir ∧ handle'=handle ∧ side'=side := by
  obtain ⟨ptr,root,pick⟩ := q.select sent waiting
  exact ⟨Word.ptr.inj (entry.directoryAt.symm.trans root),
    Word.ptr.inj (entry.handleAt.symm.trans ptr),
    by have eq := Option.some.inj (entry.pick.symm.trans pick);cases side' <;> cases side <;> simp_all⟩

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
