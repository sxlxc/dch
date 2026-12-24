module

public import DCH.Unified.Merger.SiteWorklist.Budget
public import DCH.Unified.Merger.SiteWorklist.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

def loop : Machine := repeatWhileNeq (bank 32) (bank 33) (bank 33) protectedStepRoutine
def init : Micro := .seq (.clear 33) (.clear 34)
def refineProtectedRoutine : Machine := seq (embed (init.toRoutine 33)) loop

variable {base : Rows 10} {valid : Site → Prop}

theorem loop_runs (rules : Rules base valid) {s : Memory} {xs ys : List Site}
    (st : Stacks base (view s) xs ys) (ok : ∀ x ∈ xs, valid x) :
    ∃ t result work bill, loop.Runs s t work (limit base xs ys) ∧
      Refinement base xs result bill ∧ Stacks base (view t) [] (result.reverse++ys) ∧
      work+rate*reserve result ≤ rate*reserve xs + bill + 1 := by
  cases xs with
  | nil =>
    obtain ⟨n,g,out,h⟩ := st
    generalize ptr : (view s).reg 32 = w at h
    generalize heap : (view s).heap = f at h
    cases h
    have eq : s.reg (bank 32) = s.reg (bank 33) := ptr.trans n.symm
    have sz : s.size ≤ limit base [] ys := by
      have le := out.space
      change (view s).heap.keys.card ≤ _
      have m : (physSplitter.C+1)*mass ys ≤ spaceRate*volume [] ys :=
        Nat.mul_le_mul (Nat.le_add_right ..) (by simp [volume,mass,fuel])
      rw [heap,limit];omega
    exact ⟨s,[],1,0,(whileNeq_done eq).mono le_rfl sz,.done,
      ⟨n,g,out,by rw [ptr,heap];exact .nil⟩,by simp [reserve]⟩
  | cons x xs =>
    have ne : s.reg (bank 32) ≠ s.reg (bank 33) := by
      obtain ⟨n,_,_,h⟩ := st
      change (view s).reg 32 ≠ (view s).reg 33
      generalize (view s).reg 32 = w at h ⊢
      generalize (view s).heap = f at h
      cases h
      simp [n]
    obtain ⟨u,z,k,go,⟨kids,bands,step,good,sum,post⟩,charge⟩ :=
      protectedStepRoutine_runs rules (ok x List.mem_cons_self) st
    obtain ⟨dec,small⟩ := step.smaller xs ys
    obtain ⟨t,rest,w,bill,run,trace,last,paid⟩ := loop_runs rules post
      (fun a m => (List.mem_append.mp m).elim (good a) (fun h => ok a (.tail _ h)))
    have peak : s.size + room x + 2 ≤ limit base (x::xs) ys := st.peak
    have rev : bands.reverse = bands := by cases step <;> rfl
    have us := go.output_size
    refine ⟨t,bands++rest,_,_,(whileNeq_step ne go run).mono le_rfl (by omega),
      .step step trace,by simpa only [List.reverse_append,List.append_assoc,rev] using last,?_⟩
    rw [reserve_append] at paid ⊢
    exact telescope charge paid sum
termination_by fuel xs
decreasing_by subst_vars; exact dec

def protectedSpace := 5*spaceRate+2

/-- The charge in the trace itemizes all open pieces, including children
created at run time. Register 34 holds the reversed output stack. -/
theorem refineProtectedRoutine_runs (rules : Rules base valid) {s : Memory} {xs : List Site}
    (rep : WorklistRep base ((view s).reg 32) xs s.heap) (ok : ∀ x ∈ xs, valid x) :
    ∃ t result work bill,
      refineProtectedRoutine.Runs s t work (s.size+protectedSpace*(1+mass xs)) ∧
      (view t).reg 32 = .nil ∧ WorklistRep base ((view t).reg 34) result.reverse t.heap ∧
      Refinement base xs result bill ∧ (∀ y ∈ result, y.cell.closed = true) ∧
      work + rate*reserve result ≤ rate*reserve xs + bill + 5 := by
  let u := ((view s).put 33 .nil).put 34 .nil
  have ini : (init.toRoutine 33).Runs (view s) u 3 s.size := (Step.sound _ _ rfl).1
  obtain ⟨m,go,em⟩ := embed_runs (s:=s) ini
  have st : Stacks base (view m) xs [] := by
    rw [em];exact ⟨by simp +decide [u,Store.put],base,by simp [u,Store.put];exact .nil,rep⟩
  obtain ⟨t,result,k,bill,run,steps,⟨_,g,out,h⟩,paid⟩ := loop_runs rules st ok
  generalize ptr : (view t).reg 32 = w at h
  generalize heap : (view t).heap = f at h
  cases h
  rw [List.append_nil,← heap] at out
  have sub : base.keys ⊆ s.heap.keys :=
    fun _ m => Finmap.mem_keys.mpr (rep.sub (Finmap.mem_keys.mp m))
  have sz : base.keys.card ≤ s.size := Finset.card_le_card sub
  have v := Nat.mul_le_mul_left spaceRate (volume_le xs)
  rw [← Nat.mul_assoc,Nat.mul_comm spaceRate 5] at v
  refine ⟨t,result,_,bill,(Routine.seq_runs (bank 33) go run).mono le_rfl ?_,
    ptr,out,steps,steps.closed,by omega⟩
  rw [limit,protectedSpace,Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

end DCH.Unified.Merger.SiteWorklist
