module

public import DCH.Merger.Machine.ReplaceTieExpose

import Mathlib.Tactic

/-! The second call starts at the returned handle and the renewed certificate. Its potential is exactly the intermediate potential in the bound for the first call. -/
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

variable {b0 b1 : Core f} {out : CallResult (Core f)} {raw : CallResult (Bordered.State f)}
local notation "home_" => Tie.Coding.paint C H I
local notation "new_" => Tie.Coding.paint C K Y
local notation "stock_" => Tie.Coding.domain C

local notation "mid_" => Tie.prepare I H d p
local notation "last_" => Tie.retire (Tie.prepare I H d p) d p
local notation "during_" => Tie.Coding.paint C (Tie.prepare I H d p) I
local notation "return_" => Tie.Coding.paint C (Tie.retire (Tie.prepare I H d p) d p) (I.replace d p L)
local notation "init_" => Tie.Coding.top C I H p
local notation "target_" => Tie.Coding.top C I (Tie.prepare I H d p) p
local notation "held_" => Tie.Coding.top C (I.replace d p L) (Tie.retire (Tie.prepare I H d p) d p) p
local notation "step_" => LegalReplace I d p L

variable {gate : Gate f}
local notation "handle_" => LocatorTable.locate loc (Tie.Coding.top C I H p)
local notation "needs_" => leader I H p≠d

private theorem bounds {k t peak s n r a b : ℕ}
    (size : s≤1160*(1+a+b)) (one : t+r≤n+k*3) (two : peak≤k*(1+a+b+1)) :
    6+t+40+r≤n+(k*3+2400) ∧ s+peak+46≤(k*3+2400)*(1+a+b) := by
  rw [Nat.add_mul,Nat.mul_right_comm k 3]
  have higher : k≤k*(1+a+b) := by
    exact Nat.le_mul_of_pos_right k (by omega)
  rw [Nat.mul_add k (1+a+b),Nat.mul_one] at two
  constructor <;> omega

private theorem enough {k s n a b : ℕ} (size : s≤1160*(1+a+b)) :
    6+2+n≤n+(k*3+2400) ∧ s+8≤(k*3+2400)*(1+a+b) := by
  rw [Nat.add_mul]
  constructor <;> omega

theorem Expose.correct (h : f.Suitable stock_) (ok : Allowed R I) (bits : Flags I H)
    (s : Stored C b0 I H loc) (edit : step_) (exec : Expose C b0 d handle_ gate) :
    ∃next,Exposed C b0 I H d p loc gate next := by
  obtain ⟨side,site⟩ := owner_read h ok s edit.exposed
  cases exec with
  | same test =>
    have eq := side.symm.trans test
    have same : mid_=H := by rw [Tie.prepare,ite_eq_left eq]
    obtain ⟨work,peak⟩ := enough (k:=strikeRate) (n:=b0.phi) s.size
    exact ⟨loc,by rw [same];exact s,by rw [same];rfl,fun _ _ _ => by rw [same],work,peak⟩
  | @lower raw q test run one =>
    have diff : needs_ := fun eq => test (side.trans eq)
    rw [site] at run
    have form := lower_form C ok bits edit diff
    obtain ⟨next,done⟩ := Strike.correct h form s run
    have result := done.output
    rw [C.promotion bits ok.subset ok.guard edit diff,List.map_singleton,one,List.cons.injEq] at result
    have bill := done.work
    rw [one] at bill
    obtain ⟨work,peak⟩ := bounds (k:=strikeRate) (t:=raw.time) (r:=raw.state.phi) (n:=b0.phi)
      s.size bill done.space
    refine ⟨next,done.valid,result.1,?_,work,peak⟩
    intro b shown ne
    have present := visible_point shown
    have same := C.prepared (I:=I) (H:=H) (d:=d) b ne
    have before := marked (key_mem H present) C
    have after := marked (key_mem mid_ present) C
    rw [same]
    exact done.stable _ (side_in before) (same ▸ side_in after)

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
