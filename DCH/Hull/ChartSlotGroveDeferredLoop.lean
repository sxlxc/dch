module

public import DCH.Hull.ChartSlotGroveDeferredHistory
import Mathlib.Tactic

/-! The cleanup loop follows physical successor links. On a stale point the store shrinks. On a live point the pending interval shrinks. No prefix is scanned twice. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {bs : List Bill}

def cost (Y : List Cell) (bs : List Bill) :=
  1+32*Y.length+(bs.map Bill.charge).sum

def extra (bs : List Bill) := (bs.map Bill.space).sum

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem Scanning.runs {P X : List Cell} {l : Block rep} {s : Machine}
    {H : Rows 9} {m : Rows 6} {mate : ℕ → ℕ} (st : Scanning hs ranks d node frame L A P X B l s H m mate) (present : Present l) :
    ∃t J k next Y bs,∃r : Block rep,
      loop.Runs s t (cost Y bs) (s.size+extra bs) ∧
      Safe s t ∧ Kept H m mate J k next ∧
      History hs ranks d node L H J l.lines r.lines bs ∧
      r.weight=l.weight ∧ Present r ∧ (∀q∈bs,2^q.sets.length=l.weight) ∧
      Y.length+bs.length=X.length+(bs.map Bill.reply).sum ∧
      Scanning hs ranks d node frame L A (P++Y) [] B r t J k next := by
  cases hX : X with
  | nil =>
    rw [hX] at st
    have done_ := Routine.while_done (reg:=0) (body:=body) st.doneGuard
    refine ⟨s,H,m,mate,[],[],l,done_,fun _ _ => rfl,.refl ..,.nil,rfl,present,by simp,rfl,?_⟩
    rw [List.append_nil];exact st
  | cons x X =>
    rw [hX] at st
    by_cases alive : x.point∈L
    · obtain ⟨u,step,safe,st'⟩ := st.advance_runs alive
      obtain ⟨t,J,k,next,Y,bs,r,rest,held,kept,log,mass,has_,depths,balance,post⟩ := Scanning.runs st' present
      have run := Routine.while_step st.liveGuard step rest
      refine ⟨t,J,k,next,x::Y,bs,r,run.mono ?_ ?_,safe.trans held,kept,log,mass,has_,depths,?_,?_⟩
      · simp only [cost,List.length_cons];omega
      · have lo := step.output_size
        omega
      · simp only [List.length_cons];omega
      · rw [List.append_assoc P] at post
        exact post
    · obtain ⟨u,J,k,next,Y,r,b,step,safe,initial,inv,pt,old,depth,raw,eq,mass,has_,st'⟩ := st.drop_runs alive
      have smaller : r.lines.card<l.lines.card := by
        rw [eq];exact Finset.card_erase_lt_of_mem st.contains
      obtain ⟨t,K,w,last_,Z,bs,f,rest,held,kept,log,weight,new_,depths,balance,post⟩ := Scanning.runs st' has_
      have run := Routine.while_step st.liveGuard step rest
      refine ⟨t,K,w,last_,Z,b::bs,f,run.mono ?_ ?_,safe.trans held,
        initial.trans kept,?_,weight.trans mass,new_,?_,?_,post⟩
      · simp only [cost,List.map_cons,List.sum_cons,Bill.charge];omega
      · have le := step.output_size
        simp only [extra,List.map_cons,List.sum_cons]
        omega
      · have h := st.contains
        rw [eq,←old,←pt] at log
        rw [←old,←pt] at h
        rw [←pt] at alive
        rw [←old]
        exact .erase inv alive h log
      · intro q h
        rcases List.mem_cons.mp h with rfl|h
        · exact depth
        exact (depths q h).trans mass
      · have len : b.reply=Y.length := by rw [Bill.reply,old,pt,←raw,List.length_map]
        simp only [List.length_cons,List.map_cons,List.sum_cons,len]
        rw [List.length_append] at balance
        omega
termination_by (l.lines.card,X.length)
decreasing_by
  · exact Prod.Lex.right _ (by rw [hX,List.length_cons]; exact Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ smaller

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
