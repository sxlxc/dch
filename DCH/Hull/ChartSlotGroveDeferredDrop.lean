module

public import DCH.Hull.ChartSlotGroveDeferredResume
import Mathlib.Tactic

/-! A physically marked point triggers a second descent, merger repair, report and return to the same loop. On entry, the current shell supplies both the occurrence and its matching base. -/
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

structure Bill where
  point : Point
  source : Finset Point
  sets : List (Finset Point)
  time : ℕ

def Bill.space (b : Bill) :=
  14*Upward.reports b.point b.sets+2*(packet b.source b.point).length

structure Issued (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node : ℕ) (H J : Rows 9) (b : Bill) : Prop where
  issued : ∃x n s t,Shipment hs ranks d b.point H node x b.source n s t J b.sets b.time ∧
    roundPacket.Runs s t b.time (s.size+b.space) ∧ x.point=b.point ∧
    s.reg 0=.ptr (d.base b.point) ∧ s.reg 2=.ptr x.addr

theorem branch_no {P Q : Descent.Program} {g : Comparison 37} {a b : ℕ}
    (no : g.target s=some false) (call : Q.Runs s t a b) :
    (Routine.branch g P Q).Runs s t (a+1) (max s.size b) :=
  Routine.branch_runs no call

set_option maxHeartbeats 750000 in
set_option maxRecDepth 4096 in
theorem Scanning.drop_runs
    (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) (dead : x.point∉L) :
    ∃t J k next Y,∃r : Block rep,∃b : Bill,body.Runs s t (b.time+46) (s.size+b.space) ∧
      Safe s t ∧ Kept H m mate J k next ∧
      Issued hs ranks d node H J b ∧ b.point=x.point ∧ b.source=l.lines ∧ 2^b.sets.length=l.weight ∧
      Y.map Cell.point=packet l.lines x.point ∧
      r.lines=l.lines.erase x.point ∧ r.weight=l.weight ∧ Present r ∧
      Scanning hs ranks d node frame L A P (Y++X) B r t J k next := by
  obtain ⟨u,stage,same,here,_⟩ := mark_runs st.ok
    (A:=A++P) (B:=X++B) st.family.current st.pos (st.flags _ st.contains)
  rw [decide_eq_false dead] at here
  let a := entered u x (X++B)
  obtain ⟨begin_,ok,base,slot⟩ := beginCall_runs st same
  have hit : x∈(A++P)++(x::X++B) := by simp
  obtain ⟨n,t,k,J,next,xs,time,Z,run,ready,kept,closed_,receipt,post,high,remains,_,_,_,depth,_⟩ :=
    Prepare.Operand.Index.nested_runs (src:=a) st.family st.joined hit rfl ok st.closed base slot
  let r := ((BlockState.primary hs).erase l x.point).ret
  have ids : r.lines=l.lines.erase x.point :=
    (BlockState.primary hs).erase_set _ _ st.contains
  have edited : At d J (l.lines.erase x.point) node Z :=
    ids ▸ (show At d J r.lines node Z from post.current)
  obtain ⟨Y,rfl,yp⟩ := erase_interval (A:=A++P) (B:=X++B)
    st.family.current edited remains
  let b : Bill := ⟨x.point,l.lines,xs,time⟩
  have ran : roundPacket.Runs a t time (a.size+b.space) := by
    change roundPacket.Runs a t time
      (a.size+14*Upward.reports x.point xs+2*(JoinDelete.newlyVisible l.lines r.lines).length)
      at run
    rw [ids,Nat.add_assoc] at run
    exact run
  obtain ⟨ev,guarded_⟩ := resume_exec t
  have final_ := (resume.sound 0 ev).1
  have command := Routine.seq_runs 0 begin_ (Routine.seq_runs 0 ran final_)
  have full_ := Routine.seq_runs 0 stage
    (branch_no (P:=advance.code 0) here command)
  have cur : head (Y++X++B)=head (Y++(X++B)) := by rw [List.append_assoc]
  have now := resume_ptr receipt.output edited yp
    (show t.reg 33=head (X++B) from receipt.saved 33 (by simp))
  have saved : t.reg 35=head (P++x::(X++B)) := (receipt.saved 35 (by simp)).trans
    ((same.2 35 (.inr (by decide))).trans st.first)
  have first := resume_first st.family.current saved
    (show t.reg 36=.ptr x.addr from receipt.saved 36 (by simp)) now
  obtain ⟨_,_,_,_,_,_,_,there,_⟩ := Outer.erasure_report hs l x.point st.contains
  refine ⟨resumed t,J,k,next,Y,r,b,full_.mono ?_ ?_,?_,kept,
    ⟨x,n,a,t,receipt,ran,rfl,base,slot⟩,rfl,rfl,depth,yp,ids,
    (BlockState.eraseCall hs _ _).property.weight,⟨_,there⟩,?_,high,
    ⟨ready.heap,ready.dis,ready.packed_,ready.release⟩,closed_,
    st.flags.keep kept (ids.symm ▸ Finset.erase_subset ..),st.seen,guarded_,now.trans cur.symm,?_,?_,
    receipt.output.header,receipt.clear⟩
  · have bc : beginCall.cost=8 := rfl
    have rc : resume.cost≤24 := by decide
    dsimp only [b]
    omega
  · have size : a.size=s.size := congrArg (fun h => h.keys.card) same.1
    have sub := ran.output_size
    have uq : u.size=s.size := size
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact (receipt.saved 5 (by simp)).trans (same.2 5 (.inr (by decide)))
    · exact (receipt.saved 10 (by simp)).trans (same.2 10 (.inr (by decide)))
    · exact (receipt.saved 12 (by simp)).trans (same.2 12 (.inr (by decide)))
    · exact (receipt.saved 13 (by simp)).trans (same.2 13 (.inr (by decide)))
    · exact (receipt.saved 14 (by simp)).trans (same.2 14 (.inr (by decide)))
  · rw [List.append_assoc Y];exact post
  · rw [List.append_assoc Y];exact first
  exact (receipt.saved 34 (by simp)).trans ((same.2 34 (.inr (by decide))).trans st.last)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
