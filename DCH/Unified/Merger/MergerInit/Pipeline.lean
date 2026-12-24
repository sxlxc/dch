module

public import DCH.Unified.Merger.MergerInit.Finish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

abbrev FullRegs := Pipeline.Total
theorem hregs : 10 ≤ FullRegs := (show 10 ≤ 16 by decide).trans (Nat.le_add_left _ _)

theorem initBudget : ∃ c : ℕ, 25200 ≤ c ∧ c = (((2*dirRate+3)+(82*Renew.localRate+13)+10)+(2*(4*symCmpXClock+4700)+1)+14)+25200 :=
  ⟨_,Nat.le_add_left _ _,rfl⟩

def C_init := initBudget.choose

theorem C_init_ge : 25200 ≤ C_init := initBudget.choose_spec.1

theorem C_init_eq : C_init = (((2*dirRate+3)+(82*Renew.localRate+13)+10)+(2*(4*symCmpXClock+4700)+1)+14)+25200 := initBudget.choose_spec.2

namespace Pipeline

private theorem linkCost (a k n p : ℕ) (le : k+p ≤ (a+460)*n) (pos : 0 < n) :
    k+1+(2*4+1+13242*n)+p ≤ (a+14000)*n := by
  rw [Nat.add_mul] at le
  rw [Nat.add_mul];omega

theorem materialize_runs (d : Directory) (I : Inputs) (s : Store Width 10) (frame : Rows 10)
    (aa bb : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (dir : DirStored10 d frame I.points) (left : Packet10 d frame (s.reg (old 0)) I.left aa)
    (right : Packet10 d frame (s.reg (old 1)) I.right bb) :
    let n := 1+I.left.length+I.right.length
    ∃ t k, materialize.Runs s t k (1562*n+frame.keys.card) ∧
      Materialized d I frame t ∧ k + initPotential I ≤ ((((2*dirRate+3)+(82*Renew.localRate+13)+10)+(2*(4*symCmpXClock+4700)+1)+14)+14000)*n := by
  let u := s.base (R:=Count) (K:=32)
  let b := s.extra (R:=Count) (K:=32)
  obtain ⟨v,k,one,a,le⟩ := stage_runs d I u frame aa bb legal heap dir left right
  obtain ⟨t,two,x⟩ := convert b a
  have go := Connect.link_runs (b:=b) 8 wires one two
  rw [show Banks.store u.reg b u.heap = s from Store.extend_base _,show wires.length = 4 by rfl] at go
  have := one.output_size
  exact ⟨_,_,go.mono le_rfl (by omega),x,linkCost (((2*dirRate+3)+(82*Renew.localRate+13)+10)+(2*(4*symCmpXClock+4700)+1)+14) _ _ _ le (by omega)⟩

def close : Routine Total 10 := .seq (io 9) (Cleanup.clear releaseSlots) finish

private theorem temp_length : releaseSlots.length = 18 := by
  simp [releaseSlots,stagedSlots,temp,scratchSlots,Family.allSlots,Family.slots,bothSlots,DSlots,
    leftSlots,rightSlots,boundsSlots,candidatesSlots,selectedSlots]

theorem close_runs {d : Directory} {I : Inputs} {frame : Rows 10} {u : Store Width 10}
    (b : Fin 16 → Word) (legal : I.Legal) (dir : DirStored10 d frame I.points)
    (a : Materialized d I frame u) (sz : u.size ≤ 1562*(1+I.left.length+I.right.length)+frame.keys.card) :
    ∃ t k, close.Runs (u.extend b) t k u.size ∧ Result d I frame t ∧
      k ≤ 11100*(1+I.left.length+I.right.length) := by
  obtain ⟨h,p,st⟩ := a.rows
  obtain ⟨v,k,free,hv,save,le⟩ := Cleanup.clear_runs releaseSlots (frame:=h) (s:=u.extend b)
    (by rw [Store.base_extend];exact st)
  rw [Store.base_extend] at save
  have vs : v.size = h.keys.card := by rw [Store.size,hv]
  have us : (u.extend b).size = u.size := rfl
  have space := free.output_size
  rw [us] at space le
  obtain ⟨t,go,res⟩ := finish_runs (v.extra (R:=Width) (K:=16)) legal dir p
  have eq : Banks.store u.reg (v.extra (R:=Width) (K:=16)) h = v := by
    rw [← save,← hv]
    exact Store.extend_base _
  rw [eq] at go
  refine ⟨_,_,(Routine.seq_runs (io 9) free go).mono le_rfl (by omega),res,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,heap,df,ofr,_⟩ := p.rows
  rw [temp_length,heap,rows_union_card df,rows_union_card ofr] at le
  omega

private theorem charge (a n k l q : ℕ) (le : k+q ≤ (a+14000)*n)
    (last : l ≤ 11100*n) (pos : 0 < n) : k+1+l+q ≤ (a+25200)*n := by
  rw [Nat.add_mul] at le
  rw [Nat.add_mul];omega

def program : Routine Total 10 := .seq (io 9) (materialize.bank 16) close

theorem program_runs (d : Directory) (I : Inputs) (s : Store Total 10) (frame : Rows 10)
    (aa bb : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (dir : DirStored10 d frame I.points) (left : Packet10 d frame (s.reg (io 0)) I.left aa)
    (right : Packet10 d frame (s.reg (io 1)) I.right bb) :
    let n := 1+I.left.length+I.right.length
    ∃ t k, program.Runs s t k (C_init*n+frame.keys.card) ∧
      Result d I frame t ∧ k + initPotential I ≤ C_init*n := by
  let u := s.base (R:=Width) (K:=16)
  let b := s.extra (R:=Width) (K:=16)
  obtain ⟨v,k,go,a,le⟩ := materialize_runs d I u frame aa bb legal heap dir left right
  have first := materialize.bank_runs b go
  rw [show u.extend b = s from Store.extend_base _] at first
  obtain ⟨t,l,last,res,cost⟩ := close_runs b legal dir a go.output_size
  have peak : 1562 ≤ C_init := (show 1562 ≤ 25200 by decide).trans C_init_ge
  exact ⟨t,_,(Routine.seq_runs (io 9) first last).mono le_rfl
    ((max_le le_rfl go.output_size).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ peak) _)),
    res,by rw [C_init_eq];exact charge (((2*dirRate+3)+(82*Renew.localRate+13)+10)+(2*(4*symCmpXClock+4700)+1)+14) _ _ _ _ le cost (by omega)⟩

end Pipeline

end DCH.Unified.Merger.MergerInit
