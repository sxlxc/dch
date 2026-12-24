module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Code
import Mathlib.Tactic

/-! Push one fresh marker onto the same stack as the paused and inverted cells. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}

open Contact (Bank)
open GuardWindowBridge Schedule
open CertRefine

def mark : Step R_tp 10 := .seqList [
  .alloc (port 12),.write (port 12) 1 (slot (arg 3)),.copy (port 12) (slot (arg 3))]

def fresh (s : State) := s.heap.keys.sup Nat.succ

def marked (s : State) : State :=
  let ptr := Word.ptr (fresh s)
  ⟨((s.put (port 12) ptr).put (slot (arg 3)) ptr).reg,
    s.heap.insert (fresh s) (marker (saved s (arg 3)))⟩

theorem mark_runs (s : State) :
    (mark.toRoutine (port 27)).Runs s (marked s) 5 (s.size+1) := by
  refine (Step.sound _ _ ?_).1
  simp +decide [mark,Step.exec,Step.seqList,Store.put,marked,fresh,reg_saved]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem fresh_free (s : State) : fresh s ∉ s.heap := FingerTree24Mut.fresh_notMem_heap _

theorem marked_bank (s : State) : saved (marked s) =
    Function.update (saved s) (arg 3) (.ptr (fresh s)) := by
  funext k
  by_cases eq : k = arg 3
  · subst k;simp [reg_saved,marked,Store.put]
  simp only [reg_saved,marked,Store.put,Function.update_of_ne eq,
    Function.update_of_ne (Fusion.slots_ne (Fin.val_ne_of_ne eq)),Function.update_of_ne (apart _ _)]

theorem marked_head (s : State) : (marked s).reg (port 0) = s.reg (port 0) := by
  simp +decide [marked,Store.put]

def middleBank (t : Triple) : Contact.Bank := t.reg ∘ middle
def finalBank (t : Triple) : Contact.Bank := t.extra (R:=R_tp+R_tp) (K:=R_tp)

def stamp (t : Triple) : Triple :=
  packScan (marked (primaryState t)) (middleBank t) (finalBank t)

@[simp] theorem stamp_pack (s : State) (a b : Contact.Bank) :
    stamp (packScan s a b) = packScan (marked s) a b := by
  have mid : middleBank (packScan s a b) = a :=
    funext (fun i => (Banks.left_reg (s.extend a).reg b s.heap _).trans (Banks.right_reg s.reg a s.heap i))
  have last : finalBank (packScan s a b) = b := funext (fun i => Banks.right_reg (s.extend a).reg b s.heap i)
  rw [stamp,primaryState_pack,mid,last]

def finish (t : Triple) (parked : List SiteData) (later now : List Event) :=
  if parked = [] ∧ later = now then stamp t else t

def label : TripleCode := ((mark.toRoutine (port 27)).bank R_tp).bank R_tp

theorem label_runs (s : State) (a b : Contact.Bank) :
    label.Runs (packScan s a b) (stamp (packScan s a b)) 5 (s.size+1) := by
  rw [stamp_pack]
  exact ((mark.toRoutine (port 27)).bank R_tp).bank_runs b
    ((mark.toRoutine (port 27)).bank_runs a (mark_runs s))

end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
