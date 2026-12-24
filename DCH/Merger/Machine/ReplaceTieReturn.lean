module

public import DCH.Merger.Machine.ReplaceTieRun

import Mathlib.Tactic

/-! Give back exactly the public difference. The extra owner-change message, if present, updates the pivot cell in place. All names remain usable on the next call. -/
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

variable {v u : Manager f} {name : Point → ℕ} {ans : CallResult (Manager f)}
local notation "scope_" => Tie.Book.scope I
local notation "refs_" => LocatorTable.locate loc ∘ Tie.Coding.top C I H
local notation "rep_" => Managed C v I name
local notation "newName_" => Tie.Book.extend (Tie.Book.next (Manager.book v)) name (Inputs.report I (I.replace d p L))
local notation "origin_" => Tie.Book.extend 0 (fun _ => 0) (Inputs.visible I)

local notation "ready_" => Tie.Book.Issued (Manager.book v) (Tie.Book.scope I) name refs_
local notation "patched_" => Patched C (Manager.core v) I (I.replace d p L) H last_ p L loc next out
local notation "sent_" => Tie.Book.release (Core.value (CallResult.state out))
  (Manager.book v) (name p) p (CallResult.output out)
local notation "returned_" => publish v (name p) p L out

theorem Patched.release (h : f.Suitable stock_) (edit : step_) (after : Allowed R (J))
    (links : ready_) (done : patched_) :
    Tie.Book.Released v.book name (next.locate ∘ C.top (J) last_) I (J) sent_ := by
  have payload := done.valid.value h after
  have held (q) (m : q∈I.visible) (ne : q≠p) :
      (next.locate ∘ C.top (J) last_) q=(refs_) q := done.stable _ m ne
  rw [done.output,delivered]
  split
  · rename_i present
    exact Tie.Book.restore links edit held payload present
  · rename_i gone
    exact Tie.Book.publish links edit held payload gone

def rate := patchRate+2400

structure Returned (C : Tie.Coding R) (v : Manager f) (I Y : Inputs) (name : Point → ℕ)
    (L : List Point) (ans : CallResult (Manager f)) : Prop where
  valid : Managed C ans.state Y (Tie.Book.extend v.book.next name (I.report Y))
  ordered : ans.output=(I.report Y).map (Tie.Book.extend v.book.next name (I.report Y))
  counter : ans.state.book.next=v.book.next+(I.report Y).length
  stable : ∀q∈I.visible,q∈Y.visible → Tie.Book.extend v.book.next name (I.report Y) q=name q
  work : ans.time+ans.state.phi≤v.phi+rate*(1+L.length+ans.output.length)
  peak : ans.peak≤rate*(1+I.left.length+I.right.length+L.length)

private theorem combined {a b c n r k m time old newCost hold first last peak fee : ℕ}
    (spent : time+newCost≤old+k*(1+n+r)) (room : peak≤k*(1+a+b+n))
    (x : first≤1164*(1+a+b)) (y : last≤1164*(1+c)) (bound : c≤a+b+n)
    (emit : fee≤24*r+23) (output : r=m) (report : m≤c) (pre : hold=9) :
    time+(hold+fee+8)+newCost≤old+(k+2400)*(1+n+m) ∧
      first+peak+last+(hold+fee+8)≤(k+2400)*(1+a+b+n) := by
  subst m
  rw [Nat.add_mul,Nat.add_mul]
  constructor <;> omega

theorem patched_return (h : f.Suitable stock_) (ok : Allowed R I)
    (bits : Flags I H) (s : Stored C v.core I H loc) (links : ready_) (edit : step_)
    (after : Allowed R (J)) (gone : p∉L) (done : patched_) :
    Returned C v I (J) name L returned_ := by
  have before : rep_ := ⟨H,loc,bits,s,links⟩
  have sent := done.release h edit after links
  have fin : Managed C (returned_).state (J) newName_ :=
    ⟨last_,next,done.flags,done.valid,sent.valid⟩
  have size := (patch_form C ok bits edit after gone).volume
  rw [row,List.length_map] at size
  have order := sent.report
  have full := fin.size
  rw [Nat.add_assoc 1] at full
  have count : (I.report (J)).length=(returned_).output.length := by
    exact (congrArg List.length order).trans (List.length_map _) |>.symm
  have limit : (returned_).output.length≤(J).left.length+(J).right.length := by
    rw [←count]
    exact (List.length_filter_le _ _).trans (Creation.visible_length _)
  obtain ⟨work,peak⟩ := combined done.work done.space before.size full size sent.time
    count limit (entry_time v (name p) L)
  exact ⟨fin,order,sent.counter,fun _ m _ => Tie.Book.same_name m,work,peak⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
