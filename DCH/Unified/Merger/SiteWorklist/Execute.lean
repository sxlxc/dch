module

public import DCH.Unified.Merger.SiteWorklist.Transition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Active
open DCH.Merger Inversion
open FingerTree24Mut (C_pot_del)
variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {valid : Site → Prop} {s : Memory} {x : Site} {xs ys : List Site}

theorem Action.execute {a : Action} (st : Stacks base (view s) (x::xs) ys)
    (pre : Input d base valid x a) :
    ∃ t k, a.code.Runs s t k (s.size+(room x+3)) ∧
      Output d base valid x xs ys ((view s).reg 34) t a k := by
  cases pre with
  | ray ready =>
    obtain ⟨t,r,post,_⟩ := rayStepRoutine_runs st ready
    exact ⟨t,_,r.mono le_rfl (by omega),.ray ready post⟩
  | terminal fit test =>
    obtain ⟨u,r,post⟩ := finish_runs st
    obtain ⟨t,run,eq⟩ := embed_runs (s:=s) r
    have sz : (view s).size = s.size := rfl
    exact ⟨t,_,run.mono le_rfl (by omega),.terminal (gap st fit test) (by rw [eq];exact post)⟩
  | reopen mode width ok ready avail data =>
    obtain ⟨t,k,i,m,kids,go,hit,idx,rel,post,_,fee⟩ :=
      reopenStepRoutine_runs st mode width ok ready avail data
    exact ⟨t,k,go.mono le_rfl (by omega),.reopen mode ready hit idx rel post fee⟩
  | @walk b ds mode data =>
    obtain ⟨t,k,is,zs,p,q,a,g,f,bill,run,ctx,out,tail,tree,eq,trace,phi,cost⟩ :=
      walkStepRoutine_runs st mode data
    obtain ⟨v,last,em⟩ := completeWalk_runs ctx out tail tree b
    obtain ⟨y,go,ey⟩ := embed_runs (s:=t) last
    subst v
    have sz : (view t).size ≤ s.size := run.output_size
    exact ⟨y,_,(Routine.seq_runs (bank 33) run go).mono le_rfl (by omega),
      .walk (u:=t) data ctx out tail tree eq trace phi em cost⟩
  | probe rules ok =>
    obtain ⟨t,z,k,run,post,fee⟩ := protectedStepRoutine_runs rules ok st
    exact ⟨t,k,run.mono le_rfl (by omega),.probe post fee⟩

def selected (s : Memory) (x : Site) (a b : Row) := decideStep.pick (fields x a b (view s))

/-- Dispatch is executed from the two descriptor rows. The input
invariant is required only for the action selected by those fields. -/
theorem routine_runs {a b : Row} (st : Stacks base (view s) (x::xs) ys)
    (ds : Descriptors base x a b) (pre : Input d base valid x (selected s x a b)) :
    ∃ t k, routine.Runs s t (21+1+(k+decideStep.depth)) (s.size+room x+3) ∧
      Output d base valid x xs ys ((view s).reg 34) t (selected s x a b) k := by
  obtain ⟨ins,post⟩ := inspect_runs st ds
  obtain ⟨u,go,eq⟩ := embed_runs (s:=s) ins
  rw [←eq] at post
  have pick : selected s x a b = decideStep.pick (view u) := by rw [eq];rfl
  rw [pick] at pre ⊢
  obtain ⟨t,k,run,out⟩ := Action.execute post pre
  have sz : (view s).size = s.size := rfl
  have le : u.size ≤ (view s).size := go.output_size
  have saved : (view u).reg 34 = (view s).reg 34 := by rw [eq];rfl
  rw [saved] at out
  exact ⟨t,k,(Routine.seq_runs (bank 33) go (decideStep.run run)).mono le_rfl (by omega),out⟩

end Active

end DCH.Unified.Merger.SiteWorklist
