module

public import DCH.Merger.Machine.ReplaceTieForward

import Mathlib.Tactic

/-! Execute both edit stages and the one walk of the supplied list. The internal return is either the ordered public difference or a singleton for a surviving pivot. -/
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

def spliceResult (C : Tie.Coding R) (gate : Gate f) (d : Bool) (L : List Point)
    (ans : CallResult (Core f)) : CallResult (Core f) :=
  let fee := (load C d L).time+8
  ⟨ans.state,ans.output,gate.time+ans.time+fee,gate.peak+ans.peak+fee⟩

def Patch (C : Tie.Coding R) (s : Core f) (d : Bool) (id : ℕ) (L : List Point)
    (out : CallResult (Core f)) :=
  ∃gate ans,Expose C s d id gate ∧
    Strike gate.state d gate.handle (load C d L).ret.1 (load C d L).ret.2 ans ∧
    out=spliceResult C gate d L ans

def delivered (I Y : Inputs) (p : Point) := if p∈Y.points then [p] else I.report Y

theorem delivered_size (I Y : Inputs) (p : Point) :
    (delivered I Y p).length≤1+(I.report Y).length := by
  unfold delivered
  split <;> simp

theorem delivered_visible (m : p∈I.visible) (edit : step_) :
    delivered I (J) p⊆(J).visible := by
  unfold delivered
  split
  · rename_i remains
    rw [(edit.retained_coordinate remains).2.1]
    intro q n;obtain rfl := List.mem_singleton.mp n;exact m
  · intro q n;exact (List.mem_filter.mp n).1

def patchRate := exposeRate+strikeRate*2+24

structure Patched (C : Tie.Coding R) (s : Core f) (I Y : Inputs) (H K : Finset Point)
    (p : Point) (L : List Point) (loc next : LocatorTable) (out : CallResult (Core f)) : Prop where
  valid : Stored C out.state Y K next
  flags : Flags Y K
  output : out.output=(delivered I Y p).map (next.locate ∘ C.top Y K)
  stable : ∀q∈I.visible,q≠p → next.locate (C.top Y K q)=loc.locate (C.top I H q)
  work : out.time+out.state.phi≤s.phi+patchRate*(1+L.length+(I.report Y).length)
  space : out.peak≤patchRate*(1+I.left.length+I.right.length+L.length)

theorem patch (h : f.Suitable stock_) (ok : Allowed R I) (bits : Flags I H)
    (s : Stored C b0 I H loc) (edit : step_) (after : Allowed R (J)) (gone : p∉L) :
    ∃out,Patch C b0 d handle_ L out := by
  obtain ⟨gate,start⟩ := expose h ok bits s edit
  obtain ⟨mid,valid⟩ := start.correct h ok bits s edit
  have form := patch_form C ok bits edit after gone
  obtain ⟨ans,run⟩ := form.strike h valid.valid
  refine ⟨_,gate,ans,start,?_,rfl⟩
  rw [valid.owner,(load_spec ..).1,mapped]
  exact run

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
