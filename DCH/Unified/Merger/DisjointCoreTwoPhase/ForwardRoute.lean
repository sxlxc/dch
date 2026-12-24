module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardCode
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open Dispatch DCH.Unified.JoinDelete
open scoped Classical

namespace Phase
variable {s : State} {z : SiteData} {p q l r w : Word}

theorem dispatch_at (ptr : s.reg (port 0) = .ptr z.addr)
    (data : SiteReady (ready s w) z p q l r w) :
    ∃ u, Popped (ready s w) u z p q l r w ∧
      ∀ (code : Action → Machine) {t k peak}, s.size ≤ peak →
      (code (action z)).Runs u t k peak →
      (Routine.seq (port 27) (prepare.toRoutine (port 27))
        (.seq (port 27) popAndClassifyRoutine (route code tags))).Runs s t (k+83) peak := by
  obtain ⟨a,lo⟩ := data.lo
  obtain ⟨b,hi⟩ := data.hi
  obtain ⟨v,one,save,heap,pos,tail,flag,root,tag⟩ :=
    popAndClassifyRoutine_runs data.cur data.site lo hi
  have pop : Popped (ready s w) v z p q l r w := ⟨heap,save,pos,tail,flag,root,tag,one.output_size⟩
  have mem : action z ∈ Dispatch.tags ∨ action z = .reopen := by
    generalize action z = a
    cases a <;> (repeat' (rename_i bit; cases bit)) <;> simp [Dispatch.tags]
  obtain ⟨u,other,call⟩ := route_any Dispatch.tags pop mem
  refine ⟨u,other,?_⟩
  intro code t k peak cap run
  exact (Routine.seq_runs (port 27) (prepare_runs ptr data.site).1
    (Routine.seq_runs (port 27) one (call code cap run))).mono
    (by rw [show Dispatch.tags.length = 7 by rfl];omega) (max_le cap (max_le cap le_rfl))

theorem forward_plain (ptr : s.reg (port 0) = .ptr z.addr)
    (data : SiteReady (ready s w) z p q l r w) (no : ∀ b, action z ≠ .walk b)
    (blank : saved s (arg 2) = .nil) :
    ∃ t u k sites spent, Popped (ready s w) u z p q l r w ∧
      LocalOutput (ready s w) u t z l r w (action z) sites spent ∧
      body.Runs s t (k+6) (s.size + extraSpace z (action z)) ∧
      forwardBody.Runs s t (k+8) (s.size + extraSpace z (action z)) ∧
      saved t (arg 2) = .nil ∧ saved t (arg 9) = .nil ∧
      k + archiveReserve sites ≤ siteReserve z + C_slice*spent + stepFee z := by
  obtain ⟨u,pop,call⟩ := dispatch_at ptr data
  obtain ⟨t,k,sites,spent,go,out,fee⟩ := branch_runs pop (data.localData u pop)
  have eq : forwardBranch (action z) = branch (action z) := by
    generalize action z = a at no ⊢
    cases a with
    | walk b => exact (no b rfl).elim
    | _ => rfl
  have run := call branch (Nat.le_add_right ..) go
  have run' := call forwardBranch (peak:=s.size + extraSpace z (action z)) (k:=k) (t:=t) (Nat.le_add_right ..) (by rw [eq];exact go)
  have fixed (i : Fin R_core) (a : i ≠ arg 3) (b : i ≠ Emit.source 3) (c : i ≠ arg 7) :
      saved t i = saved (ready s w) i := by
    rw [← pop.bank];exact out.fixed i a b c
  have zero : saved t (arg 9) = .nil := (fixed _ (by decide) (by decide) (by decide)).trans
    (Function.update_self ..)
  have prev : saved t (arg 2) = .nil := by
    rw [fixed _ (by decide) (by decide) (by decide),← blank]
    change (ready s w).reg (slot (arg 2)) = _
    have sep {i j : Fin R_core} (h : i.val ≠ j.val) : slot i ≠ slot j :=
      fun e => h (Nat.add_left_cancel (congrArg Fin.val e))
    simp (disch := apply sep;decide) only [ready,Store.put,Function.update_of_ne]
    rfl
  exact ⟨t,u,k+77,sites,spent,pop,out,run.mono (by omega) le_rfl,
    (Routine.seq_runs (port 27) run' (Crossing.commit_empty prev zero)).mono
      (by omega) (max_le le_rfl run.output_size),prev,zero,by unfold stepFee;omega⟩

end Phase
end DCH.Unified.Merger.DisjointCoreTwoPhase
