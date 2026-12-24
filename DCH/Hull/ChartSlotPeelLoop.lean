module

public import DCH.Hull.ChartSlotPeelStep
import Mathlib.Tactic

/-! Sweep exactly the exposed vertices at entry, retaining the nonconvex survivor tree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Cleanup (Guard guarded guard_ guarded_exec test Safe)

def cost (bs : List Bill) := 1+(bs.map Bill.charge).sum
def extra (bs : List Bill) := (bs.map Bill.space).sum

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem Walk.runs (st : Walk hs ranks d node frame A X Y l s H m mate)
    (remove : ∀x∈X,x.point∉L) :
    ∃t J k next Z bs,∃r : Block rep,
      loop.Runs s t (cost bs) (s.size+extra bs) ∧
      Safe s t ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧ Kept H m mate J k next ∧
      Cleanup.History hs ranks d node L H J l.lines r.lines bs ∧
      r.weight=l.weight ∧ (∀q∈bs,2^q.sets.length=l.weight) ∧
      bs.map Bill.point=X.map Cell.point ∧
      r.lines=l.lines \ (X.map Cell.point).toFinset ∧
      (∀{U V}, Copy H U V → Copy J U V) ∧
      Retained H J ∧ Walk hs ranks d node frame Z [] [] r t J k next := by
  induction X generalizing Y A l s H m mate with
  | nil =>
    have nil : Y=[] := by cases st.tape;rfl
    subst Y
    have stop : test.target s=some false := by
      rw [st.guarded_,st.pos,st.nil];rfl
    have done_ := Routine.while_done (reg:=0) (body:=body) stop
    exact ⟨s,H,m,mate,A,[],l,done_,fun _ _ => rfl,rfl,rfl,.refl ..,.nil,rfl,by simp,rfl,
      by simp,fun h => h,by intro _ _ _ _ _ h;exact h,st⟩

  | cons x X ih =>
    obtain ⟨y,Y,rfl⟩ : ∃z ys, Y=z::ys := by
      cases st.tape;exact ⟨_,_,rfl⟩
    have go : test.target s=some true := by
      rw [st.guarded_,st.pos,st.nil];rfl
    obtain ⟨u,J,k,next,Z,r,b,step,safe,keep,extra_,initial,inv,pt,old,depth,eq,mass,protect,rows,st'⟩ := st.step
    obtain ⟨t,K,w,last_,B,bs,f,rest,held,after,saved_,kept,log,weight,depths,points,survive,keep',saved,post⟩ :=
      ih st' (fun z hz => remove z (.tail _ hz))
    have run := Routine.while_step go step rest
    refine ⟨t,K,w,last_,B,b::bs,f,run.mono ?_ ?_,safe.trans held,after.trans keep,saved_.trans extra_,
      initial.trans kept,?_,weight.trans mass,?_,?_,?_,fun h => keep' (protect h),rows.trans saved,post⟩
    · simp only [cost,List.map_cons,List.sum_cons,Bill.charge];omega
    · have le := step.output_size
      simp only [extra,List.map_cons,List.sum_cons]
      omega
    · have h := st.contains
      have off := remove x List.mem_cons_self
      rw [eq,←old,←pt] at log
      rw [←old,←pt] at h
      rw [←pt] at off
      rw [←old]
      exact .erase inv off h log
    · intro q h
      rcases List.mem_cons.mp h with rfl|h
      · exact depth
      exact (depths q h).trans mass
    · rw [List.map_cons,pt,points];rfl
    rw [survive,eq]
    ext p;simp;tauto

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
