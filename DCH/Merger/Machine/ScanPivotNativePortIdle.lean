module

public import DCH.Merger.Machine.ScanPivotNativePortInput
import Mathlib.Tactic

/-! The manager and the native program both take the unchanged-singleton branch. Restrict the same link fields along the actual execution, without rebuilding them. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
  {ans : CallResult ResidentState}

  {bank : Store}


def Idle (bank : Store) (ans : CallResult ResidentState) (links : Table ans.state) :=
  ∀c,∀n : c∈ans.state.base.support,∃m : c∈bank.paper.base.support,
    links c n=bank.fields c m ∧ ans.state.base.view c n=bank.paper.base.view c m

theorem silent (prior : Good bank I start book) (legal : LegalReplace I d p L)
    (keep : p∈L) (run : Books.ops.replace bank.paper d (book.locate p) L ans)
    (slot : Look bank (s.reg 0) L (book.locate p) true) :
    ∃links,Idle bank ans links ∧
      Good ⟨ans.state,links⟩ target_ start (Symbolic.successor bank.paper.base book I target_ ans.state.base) := by
  have ready := prior.ready
  obtain ⟨rep,_⟩ := Books.replace_correct ready legal run
  obtain ⟨_,_,_,_,exec,_⟩ := run
  obtain ⟨_,_,action⟩ := slot
  have eq : target_=I := by
    rw [Solo.retain_one (Symbolic.Rep.legal ready) legal keep,Retained.unchanged]
  have data (c) (n : c∈ans.state.base.support) :
      ∃m : c∈bank.paper.base.support,ans.state.base.view c n=bank.paper.base.view c m := by
    obtain ⟨_,m,trace⟩ := exec c n
    obtain ⟨_,_,q,k,found⟩ := action c m
    have agree {out : CallResult (Symbolic.Concrete c)}
        (active : Labelled.Replace c.code (bank.paper.base.view c m) d (book.locate p) L out) :
        out.state=bank.paper.base.view c m := by
      cases active with
      | same => rfl
      | edit h => rw [found] at h;cases h
    exact ⟨m,agree trace.run⟩
  let links : Table ans.state := fun c n => bank.fields c (data c n).choose
  refine ⟨links,(fun c n => ⟨_,rfl,(data c n).choose_spec⟩),rep,by rw [eq];exact prior.disjoint,?_⟩
  intro c n
  change Bound c (ans.state.base.view c n) _
    (Tie.Book.extend bank.paper.base.serial book.locate fresh_) _ (bank.fields c (data c n).choose)
  rw [eq,Retained.no_report,Tie.Book.extend]
  exact Eq.mpr (congrArg (fun v => Bound c v I book.locate start (bank.fields c (data c n).choose))
    (data c n).choose_spec) (prior.attached c (data c n).choose)
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
