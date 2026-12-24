module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JoinReady
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CaptionBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)



variable (pins : Fin 6 → Word)

/-- The extra six words direct the two short walks that erase references to
the sites removed at the outer ends. The flag distinguishes an open job. -/
def pinNotes : Repair.Notes := fun i =>
  if i = 3074 then .ptr root else
  if ok : 3075 ≤ i.val ∧ i.val < 3081 then pins ⟨i.val - 3075, by omega⟩ else notes q i

theorem pinNotes_flag : pinNotes q pins 3074 = .ptr root := by simp [pinNotes]

theorem pinNotes_read (i : Fin 6) :
    pinNotes q pins ⟨3075 + i.val,by omega⟩ = pins i := by
  have low : (⟨3075+i.val,by omega⟩ : Fin 4096) ≠ 3074 := by
    intro h
    have e := congrArg Fin.val h
    change 3075 + i.val = 3074 at e
    omega
  rw [pinNotes,ite_eq_right low,dite_eq_left (by dsimp;omega)]
  exact congrArg pins (Fin.ext (by dsimp;omega))

theorem pinNotes_out (i : Fin 4096) (h : i.val < 3074 ∨ 3081 ≤ i.val) :
    pinNotes q pins i = notes q i := by
  have e : i ≠ 3074 := by
    rintro rfl
    change 3074 < 3074 ∨ 3081 ≤ 3074 at h
    omega
  rw [pinNotes,ite_eq_right e,dite_eq_right (by omega)]

theorem pinNotes_more :
    Repair.moreNotes (pinNotes q pins) = Repair.moreNotes (notes q) := by
  funext i
  apply pinNotes_out
  right
  change 3081 ≤ 3200 + i.val
  omega

def withPins (ctx : Context q) :=
  RegisterMap.words Repair.serviceSlot (ctx.registers q) (pinNotes q pins)

private theorem fields_here {m n} (f : Fin m ↪ Fin n) (a b) :
    RegisterMap.words f a b ∘ f = b := funext fun _ => RegisterMap.inside ..

private theorem fields_there {m n k} (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n) (a b)
    (dis : ∀ i j, f j ≠ g i) : RegisterMap.words f a b ∘ g = a ∘ g :=
  funext fun i => RegisterMap.outside f a b (dis i)

theorem withPins_service (ctx : Context q) :
    withPins q pins ctx ∘ Repair.serviceSlot = pinNotes q pins :=
  fields_here Repair.serviceSlot (ctx.registers q) (pinNotes q pins)

theorem withPins_prepared {ctx : Context q} {book : Indexing.Old.Journal} {i : ℕ}
    {log : Repair.Journal} {g k : Heap}
    (commit : Repair.PreparedCommit log book flip i (ctx.registers q) g k) :
    Repair.PreparedCommit log book flip i (withPins q pins ctx) g k := by
  obtain ⟨patch,sweep,u,j,run,link,heap⟩ := commit
  have outside {n : ℕ} (f : Fin n ↪ Fin R_core) (dis : ∀ i j, Repair.serviceSlot j ≠ f i) :
      withPins q pins ctx ∘ f = ctx.registers q ∘ f :=
    fields_there Repair.serviceSlot f (ctx.registers q) (pinNotes q pins) dis
  refine ⟨(outside Repair.patchSlot ?_).trans patch,
    (outside Repair.sweepSlot (fun j i => (Repair.sweep_service i j).symm)).trans sweep,
    u,j,?_,link,heap⟩
  · intro i j e
    have bad := congrArg Fin.val e
    change (Repair.serviceSlot j).val = 16 + i.val at bad
    have := Repair.beyond j
    omega
  unfold Repair.Executed
  rw [outside Repair.slot]
  · exact run
  intro i j e
  have bad := congrArg Fin.val e
  change (Repair.serviceSlot j).val = i.val at bad
  have := Repair.beyond j
  have : i.val < 16 := i.isLt
  omega

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
