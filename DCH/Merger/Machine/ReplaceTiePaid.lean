module

public import DCH.Merger.Machine.ReplaceTiePatch

import Mathlib.Tactic

/-! Cancel the intermediate potential on a complete patch. The sole replacement packet, both optional changes of locator ownership and the final tags are covered by the same charge. -/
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

private theorem combined {a b f g k j t n r u m x y h l peak temp : ℕ}
    (expose : t+m≤n+g) (spent : u+r≤m+k*(1+j+l))
    (first : peak≤g*(1+a+b)) (second : temp≤k*(1+a+b+j))
    (measured : f=18*j+3) (extra : l≤1+h) (xdef : x=t+u+(f+8)) (ydef : y=peak+temp+(f+8)) :
    x+r≤n+(g+k*2+24)*(1+j+h) ∧ y≤(g+k*2+24)*(1+a+b+j) := by
  have steps : k*(1+j+l)≤k*2*(1+j+h) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have calls : g≤g*(1+j+h) := Nat.le_mul_of_pos_right _ (by omega)
  have space : g*(1+a+b)≤g*(1+a+b+j) := Nat.mul_le_mul_left _ (by omega)
  have limit : k*(1+a+b+j)≤k*2*(1+a+b+j) := Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.add_mul]
  constructor <;> omega

theorem Patch.correct (h : f.Suitable stock_) (ok : Allowed R I) (bits : Flags I H)
    (s : Stored C b0 I H loc) (edit : step_) (after : Allowed R (J)) (gone : p∉L)
    (exec : Patch C b0 d handle_ L out) :
    ∃next,Patched C b0 I (J) H last_ p L loc next out := by
  obtain ⟨gate,ans,start,run,rfl⟩ := exec
  obtain ⟨mid,valid⟩ := start.correct h ok bits s edit
  have form := patch_form C ok bits edit after gone
  rw [valid.owner,(load_spec ..).1,mapped] at run
  obtain ⟨next,done⟩ := Strike.correct h form valid.valid run
  have order := done.output
  rw [C.delivery bits ok.legal ok.subset ok.guard edit after.subset after.guard gone] at order
  have output : ans.output=(delivered I (J) p).map (next.locate ∘ C.top (J) last_) := by
    unfold delivered
    split at order <;> rename_i eq <;> simp only [eq,↓reduceIte,List.map_map] at order ⊢ <;> exact order
  have bill := done.work
  have space := done.space
  have len : (row d L).length=L.length := List.length_map _
  rw [len] at bill space
  have extra : ans.output.length≤1+(I.report (J)).length := by
    rw [output,List.length_map];exact delivered_size ..
  obtain ⟨work,peak⟩ := combined valid.work bill valid.space space
    (load_spec C d L).2 extra rfl rfl
  refine ⟨next,done.valid,bits.after ok.legal edit gone,output,?_,work,peak⟩
  intro q m ne
  have before : C.top I mid_ q∈(during_).points :=
    side_in (marked (key_mem mid_ (visible_point m)) C)
  have now : C.top (J) last_ q∈(return_).points :=
    side_in (marked (key_mem last_ (visible_point (edit.survivors m ne))) C)
  have same := C.returned (H:=H) edit q m ne
  rw [same] at now ⊢
  exact (done.stable _ before now).trans (valid.stable q m ne)

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
