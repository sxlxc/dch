module
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubSlot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

def siteFields (cut : Bool) : List (Fin 10) :=
  if cut then [3,4,5,6] else [4,5,6,7,8,9]

def scrubRowRoutine (cut : Bool) : Routine R_win 10 :=
  ((scrubFields (siteFields cut)).toRoutine 0).bank spare

variable {s : State} {h f : Heap} {i : ℕ} {r : Row}

theorem scrubFields_exec (sp : Split s.heap h f) (cur : s.reg 2 = .ptr i)
    (read : h.lookup i = some r) (js : List (Fin 10)) :
    ∃ t g, (scrubFields js).exec s = some t ∧ Split t.heap g f ∧
      g.lookup i = some (cleaned (sitePorts.map s.reg) js r) ∧
      (∀ k, k ≠ i → g.lookup k = h.lookup k) ∧ (∀ k, k ≠ 1 → t.reg k = s.reg k) ∧
      g.keys = h.keys := by
  induction js generalizing s h r with
  | nil =>
    exact ⟨s,h,rfl,sp,by rw [read];congr 1,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  | cons j js ih =>
    obtain ⟨v,go,part,regs⟩ := scrub_exec sp cur read j
    obtain ⟨t,g,run,out,lk,same,more,keys⟩ :=
      ih part ((regs 2 (by decide)).trans cur) (Finmap.lookup_insert _)
    have eq : sitePorts.map v.reg = sitePorts.map s.reg := by
      apply List.map_congr_left
      intro j m
      have ge := ports_safe j m
      exact regs _ (by omega)
    rw [eq,cleaned_cons] at lk
    refine ⟨t,g,by rw [scrubFields,Step.exec,go,Option.bind_some,run],out,lk,
      fun k ne => (same k ne).trans (Finmap.lookup_insert_of_ne _ ne),
      fun k ne => (more k ne).trans (regs k ne),?_⟩
    rw [keys,keys_insert_eq,Finset.insert_eq_of_mem
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))]

theorem scrub_price (cut : Bool) :
    (scrubFields (siteFields cut)).cost ≤ (if cut then 168 else 252) ∧
      (scrubFields (siteFields cut)).allocs = 0 := by cases cut <;> decide

theorem scrubRowRoutine_runs {s : Store R_win 10} (cut : Bool)
    (sp : Split s.heap h f) (cur : (windowBank s).reg 2 = .ptr i) (read : h.lookup i = some r) :
    ∃ t g, (scrubRowRoutine cut).Runs s t (if cut then 168 else 252) s.size ∧
      Split t.heap g f ∧ g.lookup i = some (cleaned (sitePorts.map (windowBank s).reg) (siteFields cut) r) ∧
      (∀ k, k ≠ i → g.lookup k = h.lookup k) ∧ (∀ k, selected t k ↔ selected s k) ∧
      (∀ k, k ≠ 1 → (windowBank t).reg k = (windowBank s).reg k) ∧ g.keys = h.keys := by
  obtain ⟨v,g,ev,part,lk,same,regs,keys⟩ := scrubFields_exec (s:=windowBank s) sp cur read (siteFields cut)
  have run := (Step.sound _ 0 ev).1
  rw [(scrub_price cut).2,Nat.add_zero] at run
  let ext := s.extra (R:=124) (K:=spare)
  have call := ((scrubFields (siteFields cut)).toRoutine 0).bank_runs ext run
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  let t : Store R_win 10 := v.extend ext
  have eq : windowBank t = v := Store.base_extend ..
  refine ⟨t,g,call.mono (scrub_price cut).1 le_rfl,part,lk,same,?_,by rw [eq];exact regs,keys⟩
  intro k
  rw [← port_selection,← port_selection,eq]
  have keep : sitePorts.map v.reg = sitePorts.map (windowBank s).reg := by
    apply List.map_congr_left
    intro j m
    have ge := ports_safe j m
    exact regs _ (by omega)
  rw [keep]

end DCH.Unified.Merger.DisjointCoreWindow
