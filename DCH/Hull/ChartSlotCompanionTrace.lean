module

public import DCH.Hull.ChartSlotCompanionSim
import Mathlib.Tactic

/-! Compile the complete trace. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open PointerMachine.Protection (data)
open PointerMachine.Reserve (Sealed)
variable {P : Native R} {s u : Machine R} {x : Fin R → Word}
  {a b : P.machine.State} {f : Names}

variable {time peak : ℕ} {v t : Source R}

theorem trace (grow : RecordFields.Growing P) (path : Trace P.machine a b time peak)
    (state : Sim P a s f H z xs) :
    ∃u g K ys,Trace (program P).machine ((program P).state (entry P a.pc) s)
      ((program P).state (entry P b.pc) u) (27*time) (s.size+time) ∧
      Sim P b u g K z ys ∧ (∀i∈a.heap.keys,g i=f i) ∧ ys.length≤xs.length+time := by
  induction path generalizing s f H xs with
  | refl a =>
    exact ⟨s,f,H,xs,by simpa [Store.size,Routine.state] using Trace.refl ((program P).state (entry P a.pc) s),
      state,fun _ _ => rfl,le_rfl⟩
  | @step a b c tm pk ev _ ih =>
    obtain ⟨u,g,K,ys,one,mid,sub,hold,short⟩ := simulate state ev (grow _)
    obtain ⟨v,h,L,ls,rest,last,kept,len⟩ := ih mid
    have upper : u.size≤s.size+1 := by
      have upper' : ∀{x y k p},Trace (program P).machine x y k p → y.heap.keys.card≤p := by
        intro x y k p run
        induction run with
        | refl _ => exact le_rfl
        | step _ _ ih => exact ih.trans (le_max_right ..)
        | weaken _ _ hp ih => exact ih.trans hp
      exact upper' one
    exact ⟨v,h,L,ls,(one.then_ rest).weaken (by omega) (by omega),last,
      fun i hi => (kept _ (sub hi)).trans (hold _ hi),by omega⟩
  | weaken _ ht hp ih =>
    obtain ⟨t,g,K,ys,run,ok,keep,len⟩ := ih state
    exact ⟨t,g,K,ys,run.weaken (by omega) (by omega),ok,keep,by omega⟩


theorem run (grow : RecordFields.Growing P) (go : P.Runs v t time peak)
    (in_ : View v.heap v.reg s z []) (closed : Sealed ∅ v) :
    ∃u g K ys,(program P).Runs s u (27*time) (s.size+time) ∧
      View K (HeapFrame.row g t.reg) u z ys ∧ Embeds g ∅ t.heap K ∧
      (∀i∈v.heap.keys,g i=i) ∧ ys.length≤time := by
  obtain ⟨pc,halt,path⟩ := go
  have start : Sim P (P.state P.first v) s (Function.Embedding.refl ℕ) v.heap z [] := by
    refine ⟨closed,?_,?_⟩
    · constructor
      · change v.heap.keys=∅ ∪ v.heap.keys.image (Function.Embedding.refl ℕ);ext;simp
      · simp
      · intro i r rd
        have equal : HeapFrame.row (Function.Embedding.refl ℕ) r=r := by
          funext j;rw [row_apply];cases r j <;> rfl
        rw [equal];exact rd
      · simp
    · have eq : HeapFrame.row (Function.Embedding.refl ℕ) v.reg=v.reg := by
        funext i;rw [row_apply];cases v.reg i <;> rfl
      rw [show (P.state P.first v).reg=v.reg from rfl,eq];exact in_
  obtain ⟨u,g,K,ys,exec,state,held,len⟩ := trace grow path start
  refine ⟨u,g,K,ys,⟨entry P pc,?_,exec⟩,state.map,state.names,held,by simpa using len⟩
  simp [entry,body,dispatch,halt]
  rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
