module

public import DCH.Hull.ChartSlotArchiveLogBody
import Mathlib.Tactic

/-! Cost and completion of the logged cleanup loop, including extraction order. -/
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

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4096 in
theorem Scanning.ledger_loop {w : Word} {ps : List Point} {P X : List Cell} {l : Block rep} {s : Machine}
    {H : Rows 9} {m : Rows 6} {mate : ℕ → ℕ} (st : Scanning hs ranks d node frame L A P X B l s H m mate) (present : Present l)
    (old_ : ProtectedLog H m mate w ps) :
    ∃t J k next Y bs out_,∃r : Block rep,
      recordedLoop.Runs (ledger s w) (ledger t out_) (cost Y bs+34*bs.length) (s.size+extra bs+bs.length) ∧
      ProtectedLog J k next out_ ((bs.map Bill.point).reverse++ps) ∧
      Safe s t ∧ Kept H m mate J k next ∧
      History hs ranks d node L H J l.lines r.lines bs ∧
      r.weight=l.weight ∧ Present r ∧ (∀q∈bs,2^q.sets.length=l.weight) ∧
      Y.length+bs.length=X.length+(bs.map Bill.reply).sum ∧
      Scanning hs ranks d node frame L A (P++Y) [] B r t J k next := by
  cases hX : X with
  | nil =>
    rw [hX] at st
    have no : running.target (ledger s w)=some false := st.doneGuard
    have done_ := Routine.while_done (reg:=0) (body:=recordedBody) no
    refine ⟨s,H,m,mate,[],[],w,l,done_,old_,fun _ _ => rfl,.refl ..,.nil,rfl,present,by simp,rfl,?_⟩
    rw [List.append_nil];exact st
  | cons x X =>
    rw [hX] at st
    have yes : running.target (ledger s w)=some true := st.liveGuard
    by_cases alive : x.point∈L
    · obtain ⟨u,step,safe,st'⟩ := st.ledger_advance w alive
      obtain ⟨t,J,k,next,Y,bs,out_,r,rest,kept_,held,kept,log,mass,has_,depths,balance,post⟩ := Scanning.ledger_loop st' present old_
      have run := Routine.while_step yes step rest
      refine ⟨t,J,k,next,x::Y,bs,out_,r,run.mono ?_ ?_,kept_,safe.trans held,kept,log,mass,has_,depths,?_,?_⟩
      · simp only [cost,List.length_cons];omega
      · have lo : u.size≤s.size := step.output_size
        change max (max s.size s.size) (max u.size _)≤_
        omega
      · simp only [List.length_cons];omega
      · rw [List.append_assoc P] at post
        exact post
    · obtain ⟨u,J,k,next,Y,head_,r,b,step,recorded_,safe,initial,inv,pt,old,depth,raw,eq,mass,has_,st'⟩ := st.ledger_drop old_ alive
      have smaller : r.lines.card<l.lines.card := by
        rw [eq];exact Finset.card_erase_lt_of_mem st.contains
      obtain ⟨t,K,w,last_,Z,bs,out_,f,rest,kept_,held,kept,log,weight,new_,depths,balance,post⟩ := Scanning.ledger_loop st' has_ recorded_
      have run := Routine.while_step yes step rest
      refine ⟨t,K,w,last_,Z,b::bs,out_,f,run.mono ?_ ?_,?_,safe.trans held,
        initial.trans kept,?_,weight.trans mass,new_,?_,?_,post⟩
      · simp only [cost,List.map_cons,List.sum_cons,List.length_cons,Bill.charge];omega
      · have le : u.size≤s.size+b.space+1 := step.output_size
        change max (max s.size (s.size+b.space+1)) (max u.size _)≤_
        simp only [extra,List.map_cons,List.sum_cons,List.length_cons]
        omega
      · simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,pt] using kept_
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
