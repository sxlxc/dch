module

public import DCH.Merger.Machine.ReplaceDirectBase

import Mathlib.Tactic

/-! Store the original coordinates and the two tag bits in fields of each active input base. A removed base loses these fields with its other contents. The walk reads the physical links of the source or of the input packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Labelled
open Seeding Rim Tie
open PaperReplace.Extended (Domain)
open Bordered (State)
variable {f : Rim.Frame} {R H K : Finset Point} {Y : Inputs} {C : Tie.Coding R}
  {w z : Bordered.State f} {loc next : LocatorTable} {a b : Tie.Mark}
  {ms : List Tie.Mark}

/-- Extra fields of a base, defined only up to their values at live addresses. -/
abbrev Labels := ℕ → Tie.Mark

def empty : Labels := fun _ => ⟨(0,0),.right⟩

def base (h : Storage) (start : Word) : ℕ :=
  match start with
  | .ptr i => match FingerTree.Code.read h i 0 with
    | some (.ptr j) => j
    | _ => 0
  | _ => 0

def step (h : Storage) (start : Word) : Word :=
  match start with
  | .ptr i => (FingerTree.Code.read h i 1).getD .nil
  | _ => .nil

def stamp (h : Storage) (old : Labels) : Word → List Tie.Mark → TimeM ℕ Labels
  | _,[] => do
    TimeM.tick 2
    pure old
  | cursor,a::xs => do
    TimeM.tick 16
    let rest ← stamp h old (step h cursor) xs
    pure (Function.update rest (base h cursor) a)

def write (old : Labels) (id : Tie.Mark → ℕ) : List Tie.Mark → Labels
  | [] => old
  | a::xs => Function.update (write old id xs) (id a) a

variable {h : Storage} {old : Labels} {id : Tie.Mark → ℕ} {ys xs : List Cell}

theorem stamp_fields (chain : Chain h 1 (xs++ys)) (rows : xs.map Cell.base=ms.map id) :
    (stamp h old (head (xs++ys)) ms).ret=write old id ms ∧
    (stamp h old (head (xs++ys)) ms).time=16*ms.length+2 := by
  induction ms generalizing xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ms ih =>
    cases xs with
    | nil => simp at rows
    | cons c xs =>
      obtain ⟨addr,tail⟩ := List.cons.inj rows
      obtain ⟨r,m,one,two,_,next⟩ := chain
      have past := ih next tail
      have here : base h (.ptr c.addr)=id a := by
        simp only [base,FingerTree.Code.read,m,Option.map_some,one,addr]
      have ahead : step h (.ptr c.addr)=head (xs++ys) := by
        simp [step,FingerTree.Code.read,m,two]
      have first : head ((c::xs)++ys)=.ptr c.addr := rfl
      simp only [first,stamp,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,
        TimeM.time_tick,here,ahead,past.1,past.2,write,List.length_cons]
      exact ⟨trivial,by omega⟩

theorem at_write (m : a∈ms) (distinct : ∀b∈ms,id a=id b → a=b) : write old id ms (id a)=a := by
  induction ms with
  | nil => simp at m
  | cons b ms ih =>
    by_cases same : id a=id b
    · have e := distinct b List.mem_cons_self same
      subst b
      simp [write]
    rw [write,Function.update_of_ne same]
    exact ih ((List.mem_cons.mp m).resolve_left fun e => same (congrArg _ e))
      (fun _ h => distinct _ (.tail _ h))

theorem keep_write {i : ℕ} (fresh : ∀b∈ms,i≠id b) : write old id ms i=old i := by
  induction ms with
  | nil => rfl
  | cons b ms ih =>
    rw [write,Function.update_of_ne (fresh b List.mem_cons_self)]
    exact ih (fun _ h => fresh _ (.tail _ h))

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
