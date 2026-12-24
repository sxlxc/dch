module

public import DCH.Merger.Machine.ScanPivotNativePortRegister
import Mathlib.Tactic

/-! Attach two directional pointers to the live manager and compact rows. The interpreters for all later finite projections return the same ordered handle list. -/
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

structure Links where
  forward : Pointers
  reverse : Pointers

structure Bound (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (I : Inputs)
    (name loc : Point → ℕ) (b : Links) : Prop where
  tags : Tagged c v₀ I name
  map : Map c v₀ I loc b.forward
  back : ∀q∈I.visible,b.reverse (loc q)=name q

structure Store where
  paper : ResidentState
  fields : ∀c∈paper.base.support,Links

structure Good (host : Store) (I : Inputs) (loc : Point → ℕ) (book : LocatorTable) : Prop where
  ready : Books.represented host.paper I book
  disjoint : exclusive I
  attached : ∀c,∀n : c∈host.paper.base.support,
    Bound c (host.paper.base.view c n) I book.locate loc (host.fields c n)

def openLinks (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (w : Memory)
    (I : Inputs) (ids : List ℕ) : TimeM ℕ (List ℕ × Links) := do
  let links ← attach c v₀ w I.left I.right
  let answer ← reverse_ v₀ links (fun _ => 0) ids
  pure (answer.1,⟨links,answer.2⟩)

def newLinks (c : Specialized.Setting) (v₀ v₁ : Labelled.Manager c.inner)
    (before : Links) (w : Memory) (d : Bool) (L : List Point) (ids : List ℕ) :
    TimeM ℕ (List ℕ × Links) := do
  let links ← patch c v₀ w before.forward d L
  let answer ← reverse_ v₁ links before.reverse ids
  pure (answer.1,⟨links,answer.2⟩)

theorem open_spec (fits : I.points⊆c.domain) (dis : exclusive I)
    (st : Staged w I dir l r A B loc seen)
    (run : (Specialized.ops c).create I.left I.right out) :
    let init := openLinks c out.state w I out.output
    init.ret.1=I.visible.map loc ∧
    Bound c out.state I (Tie.Book.first I) loc init.ret.2 ∧
    init.time≤64*(I.left.length+I.right.length)+74 := by
  have tags := first fits st.legal run
  obtain ⟨present,cost⟩ := attach_spec tags fits st dis
  obtain ⟨order,back,bill⟩ := reverse_spec tags fits st dis present
    (fun _ => 0) (List.Subset.refl _) (Specialized.create_correct fits st.legal run).output
    (fun _ h no => (no h).elim)
  simp only [openLinks,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,cost,bill]
  exact ⟨order,⟨tags,present,back⟩,by have := Creation.visible_length I;omega⟩

theorem renew_spec {links : Links} (prior : Bound c v₀ I name start links) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (legal : LegalReplace I d p L) (gone : p∉L) (now : exclusive target_)
    (run : (Specialized.ops c).replace v₀ d (name p) L out)
    (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (stable : ∀q∈I.points,loc q=start q) :
    let init := newLinks c v₀ out.state links w d L out.output
    init.ret.1=(fresh_).map loc ∧
    Bound c out.state target_ (Tie.Book.extend v₀.book.next name fresh_) loc init.ret.2 ∧
    init.time≤71*L.length+26*out.output.length+23 := by
  obtain ⟨tags,shift⟩ := prior.tags.update fits fit ok dis legal gone run
  have post_ := Specialized.replace_correct fits fit ok prior.tags.rep legal run
  obtain ⟨present,cost⟩ := patch_spec tags fits fit ok now legal gone shift up stable prior.map
  have keep (q) (hq : q∈(target_).visible) (no : q∉fresh_) :
      links.reverse (loc q)=Tie.Book.extend v₀.book.next name fresh_ q := by
    have old : q∈I.visible := by
      by_contra neg
      exact no (List.mem_filter.mpr ⟨hq,decide_eq_true neg⟩)
    rw [post_.stable q old hq,stable _ (upperVertices_subset _ (mem_upperChain.mp old)),prior.back _ old]
  obtain ⟨order,back,bill⟩ := reverse_spec tags fit up.historical now present links.reverse
    (fun _ h => (List.mem_filter.mp h).1) post_.ordered keep
  simp only [newLinks,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,bill]
  exact ⟨order,⟨tags,present,back⟩,by rw [post_.ordered,List.length_map];unfold Inputs.report;omega⟩
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
