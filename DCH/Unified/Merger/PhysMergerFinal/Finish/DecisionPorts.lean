module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Plugs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CommitProgram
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
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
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

open BackPrep (Source storeReg)
variable {M : ℕ} (v : Fin M → Word)

def boxIx (i : Fin (8+8)) : Fin WindowSize :=
  dataIx (Fin.castAdd Wipe (Fin.castAdd Pad (Fin.natAdd bankSize i)))

def logSource (M : ℕ) (i : Fin (80+32)) : Source (Space M) :=
  if i = 2 then .copy (origin M (boxIx (Fin.natAdd 8 5)))
  else if i = 1 then .copy (origin M (boxIx (Fin.castAdd 8 5)))
  else .copy (undoIx M i)

def noteSource (M : ℕ) (i : Fin 4096) : Source (Space M) :=
  if i = 3072 then .copy (origin M (argIx 127)) else
  if i = 3073 then .copy (origin M (argIx 6)) else
  if i = 3074 then .nil else .copy (Fin.natAdd (WindowSize+8+M) (Fin.natAdd (80+32) i))

def notes (q : Routed r y events div initial final s a elapsed work) : Repair.Notes :=
  fun i => if i = 3072 then q.packet (argIx 127) else
    if i = 3073 then q.packet (argIx 6) else
    if i = 3074 then .nil else journal q (Fin.natAdd (80+32) i)

def regs (q : Routed r y events div initial final s a elapsed work) :=
  RegisterMap.words Repair.serviceSlot (Repair.withLog q.selected.ls q.selected.rs (logWords q)) (notes q)

theorem noteSource_eq (i : Fin 4096) : (noteSource M i).value (signals q v) = notes q i := by
  unfold noteSource notes
  split
  · exact earlier q v _
  split
  · exact earlier q v _
  split
  · rfl
  exact Banks.right_reg ..

private theorem regs_here {m n} (f : Fin m ↪ Fin n) (a b) :
    RegisterMap.words f a b ∘ f = b := funext fun _ => RegisterMap.inside ..

private theorem regs_there {m n k} (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin n) (a b)
    (dis : ∀ i j, f j ≠ g i) : RegisterMap.words f a b ∘ g = a ∘ g :=
  funext fun i => RegisterMap.outside f a b (dis i)

theorem notes_eq : regs q ∘ Repair.serviceSlot = notes q :=
  regs_here Repair.serviceSlot (Repair.withLog q.selected.ls q.selected.rs (logWords q)) (notes q)

theorem regs_log : regs q ∘ Repair.patchSlot =
    Repair.withLog q.selected.ls q.selected.rs (logWords q) ∘ Repair.patchSlot := by
  unfold regs
  apply regs_there
  intro i j e
  have bad := congrArg Fin.val e
  change (Repair.serviceSlot j).val = 16 + i.val at bad
  have := Repair.beyond j
  omega

theorem regs_tip : regs q ∘ Repair.slot = Repair.memo q.selected.ls q.selected.rs ∘ Repair.slot := by
  refine Eq.trans ?_ (Repair.unchanged _ _ (logWords q))
  unfold regs
  apply regs_there
  intro i j e
  have bad := congrArg Fin.val e
  change (Repair.serviceSlot j).val = i.val at bad
  have := Repair.beyond j
  have : i.val < 16 := i.isLt
  omega

def policy (M : ℕ) (j : Fin R_core) : Source (Space M) :=
  if h : ∃ i, Repair.serviceSlot i = j then noteSource M h.choose
  else if h : ∃ i, Repair.patchSlot i = j then logSource M h.choose
  else if h : ∃ i, Repair.slot i = j then .copy (origin M (boxIx h.choose)) else .nil

theorem boxIx_eq (i : Fin (8+8)) :
    q.packet (boxIx i) = Repair.tape q.selected.ls q.selected.rs i := by
  rw [Routed.packet,Function.comp_apply,boxIx,dataIx_eq]
  refine (congrFun q.full _).trans ?_
  exact (Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.right_reg ..))

theorem logSource_eq (i : Fin (80+32)) :
    (logSource M i).value (signals q v) =
      Repair.suppress (logWords q) (q.selected.ls 5) (q.selected.rs 5) i := by
  unfold logSource Repair.suppress
  split
  · subst i
    rw [Function.update_self]
    exact (earlier q v _).trans ((boxIx_eq q _).trans (Banks.right_reg ..))
  next ne =>
    rw [Function.update_of_ne ne]
    split
    · subst i
      rw [Function.update_self]
      exact (earlier q v _).trans ((boxIx_eq q _).trans (Banks.left_reg ..))
    next off =>
      rw [Function.update_of_ne off]
      exact undo_eq q v i

theorem policy_eq :
    Dock.data (policy M) (signals q v) = regs q := by
  funext i
  unfold Dock.data policy regs Repair.withLog Repair.memo RegisterMap.words
  split
  · exact noteSource_eq q v _
  split
  · exact logSource_eq q v _
  split <;> simp only [Source.value,earlier,boxIx_eq]

def choiceIx (d : Bool) (i : Fin (16+16)) : Fin WindowSize :=
  dataIx (Fin.castAdd Wipe (Fin.natAdd Depth
    (if d then Fin.natAdd (16+16) i else Fin.castAdd (16+16) i)))

def bankAt (q : Routed r y events div initial final s a elapsed work) (d : Bool) :=
  if d then (q.selected.high.registers ∅).reg else (q.selected.low.registers ∅).reg

theorem padIx_eq (i : Fin Pad) :
    q.packet (dataIx (Fin.castAdd Wipe (Fin.natAdd Depth i))) =
      padRegs q.selected.low q.selected.high i := by
  rw [Routed.packet,Function.comp_apply,dataIx_eq]
  refine (congrFun q.full _).trans ?_
  exact (Banks.left_reg ..).trans (Banks.right_reg ..)

theorem choiceIx_eq (d : Bool) (i : Fin (16+16)) :
    q.packet (choiceIx d i) = bankAt q d i := by
  rw [choiceIx,padIx_eq]
  cases d
  · exact Banks.left_reg ..
  exact Banks.right_reg ..

def contour (M : ℕ) : Fin 6 → Source (Space M) :=
  ![.copy (origin M (hullIx 0)),.copy (origin M (hullIx 1)),.copy (origin M (hullIx 2)),
    .copy (origin M (argIx 31)),.nil,.nil]

theorem contour_eq {w : Hull.Window} (read : HullRead job w)
    (memo : Remembered h (u p) root (savedHull r)) :
    Dock.data (contour M) (signals q v) = BackPrep.hullPorts w [] := by
  obtain ⟨_,hp,left,right⟩ := read.pivot
  obtain ⟨_,hh,top⟩ := read.head
  obtain ⟨_,_,hp',hh',l,r,t⟩ := memo
  cases Option.some.inj (hp'.symm.trans hp)
  cases Option.some.inj (hh'.symm.trans hh)
  funext i;fin_cases i
  · exact (earlier q v _).trans ((q.hullReg 0).trans (l.trans left))
  · exact (earlier q v _).trans ((q.hullReg 1).trans (r.trans right))
  · exact (earlier q v _).trans ((q.hullReg 2).trans (t.trans top))
  · exact (earlier q v _).trans (q.rootReg.trans (congrArg Word.ptr read.rootAt.symm))
  all_goals rfl

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
