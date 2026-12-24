module

public import DCH.Merger.Machine.ScanPivotNativePortChannel
import Mathlib.Tactic

/-! For every finite interpretation of the same two-book run, the pointer channels recover the same native handle stream at the same linear budget. -/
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


abbrev Table (b : ResidentState) := ∀c∈b.base.support,Links
variable {links : Table ans.state} {ids : List ℕ}

def Begin (w : Memory) (I : Inputs) (ans : CallResult ResidentState) (links : Table ans.state)
    (ids : List ℕ) :=
  ∀c,∀n : c∈ans.state.base.support,
    let z := openLinks c (ans.state.base.view c n) w I ans.output
    z.ret=(ids,links c n) ∧ z.time≤64*(I.left.length+I.right.length)+74

def Relay (bank : Store) (w : Memory) (d : Bool) (L : List Point) (ans : CallResult ResidentState)
    (links : Table ans.state) (ids : List ℕ) :=
  ∀c,∀n : c∈ans.state.base.support,∃m : c∈bank.paper.base.support,
    let z := newLinks c (bank.paper.base.view c m) (ans.state.base.view c n)
      (bank.fields c m) w d L ans.output
    z.ret=(ids,links c n) ∧ z.time≤71*L.length+26*ans.output.length+23

theorem start_good (st : Staged w I dir l r A B loc seen) (dis : exclusive I)
    (run : Books.ops.create I.left I.right ans) :
    ∃links,Begin w I ans links (I.visible.map loc) ∧
      Good ⟨ans.state,links⟩ I loc (Symbolic.table ans.state.base (Tie.Book.first I)) := by
  obtain ⟨rep,_⟩ := Books.create_correct st.legal run
  obtain ⟨_,_,_,exec,_⟩ := run
  let links : Table ans.state := fun c n => (openLinks c (ans.state.base.view c n) w I ans.output).ret.2
  refine ⟨links,?_,rep,dis,?_⟩
  · intro c n
    obtain ⟨fits,call⟩ := (exec c n).1
    obtain ⟨order,_,cost⟩ := open_spec fits dis st call
    exact ⟨Prod.ext order rfl,cost⟩
  · intro c n
    obtain ⟨fits,call⟩ := (exec c n).1
    exact (open_spec fits dis st call).2.1

theorem changed (prior : Good bank I start book)
    (legal : LegalReplace I d p L) (gone : p∉L) (now : exclusive target_)
    (run : Books.ops.replace bank.paper d (book.locate p) L ans)
    (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (stable : ∀q∈I.points,loc q=start q) :
    ∃links,Relay bank w d L ans links ((fresh_).map loc) ∧
      Good ⟨ans.state,links⟩ target_ loc (Symbolic.successor bank.paper.base book I target_ ans.state.base) := by
  have ready := prior.ready
  obtain ⟨rep,_⟩ := Books.replace_correct ready legal run
  obtain ⟨_,_,_,_,exec,_⟩ := run
  have content (c : Specialized.Setting) (n : c∈ans.state.base.support) :
      ∃m : c∈bank.paper.base.support,
        let z := newLinks c (bank.paper.base.view c m) (ans.state.base.view c n)
          (bank.fields c m) w d L ans.output
        z.ret.1=(fresh_).map loc ∧ z.time≤71*L.length+26*ans.output.length+23 ∧
        Bound c (ans.state.base.view c n) target_
          (Tie.Book.extend bank.paper.base.serial book.locate fresh_) loc z.ret.2 := by
    obtain ⟨sub,m,trace⟩ := exec c n
    have fits := (Symbolic.Rep.members ready c m).1
    obtain ⟨order,current,cost⟩ := renew_spec (prior.attached c m) fits
      (Symbolic.fits fits sub) (Symbolic.Rep.legal ready) prior.disjoint legal gone now trace.run up stable
    rw [(bank.paper.base.uniform _ m).2.2] at current
    exact ⟨m,order,cost,current⟩
  let choice := fun c n => (content c n).choose
  let links : Table ans.state := fun c n =>
    (newLinks c (bank.paper.base.view c (choice c n)) (ans.state.base.view c n)
      (bank.fields c (choice c n)) w d L ans.output).ret.2
  exact ⟨links,(fun c n => ⟨choice c n,Prod.ext (content c n).choose_spec.1 rfl,
      (content c n).choose_spec.2.1⟩),
    rep,now,(fun c n => (content c n).choose_spec.2.2)⟩
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
