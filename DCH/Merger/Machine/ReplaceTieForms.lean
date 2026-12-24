module

public import DCH.Merger.Machine.ReplaceTieStrike

import Mathlib.Tactic

/-! Both uses of the internal merger satisfy the full splice precondition. No assumption is needed about where the hidden copy lies in the other list. -/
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

def single (p : Point) : List Tie.Mark := [⟨p,.low⟩]

theorem lower_form (C : Tie.Coding R) (ok : Allowed R I) (bits : Flags I H)
    (edit : step_) (diff : leader I H p≠d) :
    Shape C I H false p (single p) I mid_ := by
  obtain ⟨legal,effect⟩ := C.lower_edit bits ok.legal ok.guard ok.subset edit diff
  obtain ⟨_,old,mem,_,high⟩ := bits.hidden edit.present diff
  have own : p∈R := ok.subset (visible_point edit.exposed)
  refine ⟨ok,ok,legal,effect,?_,?_⟩
  · intro same
    have eq : C.top I H p=C.lower p := List.mem_singleton.mp same
    have bad := C.injective (show key I H p∈pool R from mem_pool.mpr own)
      (show (⟨p,.low⟩ : Tie.Mark)∈pool R from mem_pool.mpr own) eq
    simp [Tie.key,Tie.mark,old,high] at bad
  · intro a ma
    obtain rfl := List.mem_singleton.mp ma
    have add : p∈mid_ := by rw [Tie.prepare,ite_eq_right diff];exact Finset.mem_insert_self ..
    refine ⟨?_,rfl⟩
    have placed := on_marks I mid_ false (on_mem mid_ mem)
    simpa [mark,add] using placed

theorem patch_form (C : Tie.Coding R) (ok : Allowed R I) (bits : Flags I H)
    (edit : step_) (after : Allowed R (J)) (gone : p∉L) :
    Shape C I mid_ d p (row d L) (J) last_ := by
  obtain ⟨legal,effect⟩ := C.patch_edit bits ok.legal ok.guard ok.subset edit after.subset gone
  rw [mapped] at legal effect
  have removed : C.top I mid_ p ∉ (row d L).map C.send := by
    intro mem
    obtain ⟨a,m,same⟩ := List.mem_map.mp mem
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    have current := after.subset (side_in (inserted ok.legal edit gone mq))
    have prior := ok.subset (visible_point edit.exposed)
    have eq := C.injective (show Tie.mark ∅ d q∈pool R from mem_pool.mpr current)
      (show key I mid_ p∈pool R from mem_pool.mpr prior) same
    have qeq : q=p := congrArg Tie.Mark.pt eq
    exact gone (qeq ▸ mq)
  refine ⟨ok,after,legal,effect,removed,?_⟩
  · intro a ma
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp ma
    have mem := inserted ok.legal edit gone mq
    have reach := after.subset (side_in mem)
    refine ⟨recover C after (mem_pool.mpr reach) ?_,mark_side ..⟩
    rw [←effect]
    exact side_in (inserted (ok.domain C mid_).legal legal removed (List.mem_map_of_mem ma))

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
