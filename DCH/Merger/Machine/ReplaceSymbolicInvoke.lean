module

public import DCH.Merger.Machine.ReplaceSymbolicStore

import Mathlib.Tactic

/-! An event hands the bridge subroutine two shell pointers and an orientation bit. Six more register values come from the common queue state. The installation reads the two stable handles and writes one predecessor pointer. -/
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


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}

open Tie (Boundary Level PairForm)
open Perturb (HasSign)
variable {N : ℕ}

open Tie (Field Kind Payload)
variable {M : ℕ}

namespace Search
open BridgeCode (Rules classifier)
variable {D E : Finset Payload} {a b : Payload}

open FingerTree.Code SourceSplice
open BridgeCode (Position Directory Arc targetCell firstArc clipped selected)
variable {q : Cell} {h : Storage}

variable {m : Heap} {arcs : List Arc} {i n : ℕ}

variable {U : Finset Point} {chain : SearchChain U} {side f : Bool} {jumps : Bypasses}
  {t : BridgeCode.Tape chain side} {tbl : BridgeCode.Tables t jumps} {w : Window}

variable {e : ExecutedSearch} {P : BridgeCode.Layout e} {st : SearchPosition}
local notation "inRange_" => SearchPosition.Valid st (SearchChain.length (ExecutedSearch.A e)) (SearchChain.length (ExecutedSearch.B e)) (ExecutedSearch.gi e) (ExecutedSearch.gj e)
local notation "l_" => BridgeCode.Tape.cell (BridgeCode.Layout.l P) (Window.atIndex (SearchPosition.left (ExecutedSearch.start e)))
local notation "r_" => BridgeCode.Tape.cell (BridgeCode.Layout.r P) (Window.atIndex (SearchPosition.right (ExecutedSearch.start e)))
local notation "left_" => SearchChain.node (ExecutedSearch.A e) (Window.atIndex (SearchPosition.left st))
local notation "right_" => SearchChain.node (ExecutedSearch.B e) (Window.atIndex (SearchPosition.right st))
local notation "which_" => Merger.direction left_ right_ (ExecutedSearch.z e)

variable {v : BridgeCode.Mem}


open BridgeCode (Reg Saved SavedRows headReg savedArcs savedLookups Origin FromEvent Launched
  FacingRow fullTables face_contiguous facing_row rawSound chainL chainR searchCost)
open BridgeCode.RequestHeap (World commit commit_frame)
variable {W : World} {x y : Point} {bank : Bool → List BridgeCode.Saved} {rev : Bool}
  {xs ys : List Cell} {es : List BridgeCode.Saved}

structure Args where
  rev : Bool
  l : ℕ
  r : ℕ

def wire (regs : Reg → Word) (a : Args) (i : Reg) : Word :=
  match i.val with
  | 0 => .ptr a.l
  | 1 => .ptr a.r
  | 16 => regs (BridgeCode.header a.rev)
  | 17 => regs (BridgeCode.header (!a.rev))
  | 24 => regs (headReg a.rev false)
  | 25 => regs (headReg a.rev true)
  | 26 => regs (headReg (!a.rev) false)
  | 27 => regs (headReg (!a.rev) true)
  | _ => regs i

def attach (m : Heap) (out : ℕ × ℕ) : TimeM ℕ Heap :=
  ⟨store m ((lookup m out.2 2).getD 0) 5 (lookup m out.1 2),4⟩

inductive Invoke (m : Heap) (regs : Reg → Word) (a : Args) : ℕ × ℕ → Heap → ℕ → Prop where
  | write {out : ℕ × ℕ} {k : ℕ} (run : Find m (wire regs a) out k) :
      Invoke m regs a out (attach m out).ret (16+k+(attach m out).time)

theorem Invoke.unique {regs : Reg → Word} {a : Args} {out out' : ℕ × ℕ} {m' m'' : Heap} {k j : ℕ}
    (one : Invoke m regs a out m' k) (two : Invoke m regs a out' m'' j) :
    out=out' ∧ m'=m'' ∧ k=j := by
  cases one with
  | write u =>
    cases two with
    | write v =>
      obtain ⟨rfl,rfl⟩ := u.unique v
      exact ⟨rfl,rfl,rfl⟩

def factor := 47+perTest

theorem proportional (n : ℕ) : 16+budget n+4 ≤ factor*searchCost n := by
  have scalar (c : ℕ) : 16+(24+c*(n+1)+3)+4 ≤ (47+c)*(n+1) := by
    rw [Nat.add_mul]
    omega
  refine (scalar perTest).trans (Nat.mul_le_mul_left _ ?_)
  unfold searchCost walkBudget
  have := Nat.mul_le_mul_left (n+1) (show 1≤BridgeCode.iteration.cost+2 by omega)
  rw [Nat.mul_one] at this
  omega

theorem attach_spec (rep : Mirrors m h D s) {out : ℕ × ℕ} {l r : ℕ}
    (left : FingerTree.Code.read h out.1 2=some (.ptr l))
    (right : FingerTree.Code.read h out.2 2=some (.ptr r)) (live : r∈h.keys) :
    Mirrors (attach m out).ret (setField h r 5 (.ptr l)) D s ∧
      lookup (attach m out).ret r 5=some l ∧ (attach m out).ret.keys=m.keys := by
  simp only [attach,rep.link _ _ _ left,rep.link _ _ _ right,ptr,Option.getD_some]
  refine ⟨rep.overwrite (j:=5) live (by decide) (by decide) (.ptr l),?_,store_keys ..⟩
  rw [store_field (rep.keys.symm ▸ live)]
  simp

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
