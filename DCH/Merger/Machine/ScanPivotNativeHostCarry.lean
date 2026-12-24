module

public import DCH.Merger.Machine.ScanPivotNativeHostComplete
import Mathlib.Tactic

/-! The actual coded references survive the priority and book operations, including both public border guards. -/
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

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

local notation "next_" => (address c out.state (I.replace d p L))
theorem carry (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (edit : LegalReplace I d p L) (gone : p∉L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out) :
    ∀q∈(src_).visible,q≠p → next_ q=ref_ q := by
  obtain ⟨idx,book,st,issued,same⟩ := state
  have old := Specialized.allowed fits ok
  have fresh := Specialized.allowed fit edit.result
  have comm := c.bracket.commute fits edit.present L
  rw [←comm] at fresh
  have legal := c.bracket.edit fits fit edit
  have found := Labelled.entry_value old legal (C:=c.code) (H:=∅) (loc:=book) (v:=v₀) issued
  change Labelled.Replace _ _ _ _ _ _ at run
  rw [same _ edit.exposed] at run
  have lead := Bordered.owner (unique fits dis)
    (Tie.leader_mem ∅ (Tie.side_in legal.present)) legal.present
  have prep : Tie.prepare src_ ∅ d p=∅ := by rw [Tie.prepare,ite_eq_left lead]
  have retired : Tie.retire (Tie.prepare src_ ∅ d p) d p=∅ := by rw [prep];cases d <;> simp [Tie.retire]
  cases run with
  | same lookup =>
    rw [found,Option.some.injEq,Prod.mk.injEq] at lookup
    exact False.elim (gone (of_decide_eq_true (Prod.mk.inj lookup.2).2))
  | @edit q ref out lookup action =>
    rw [found,Option.some.injEq,Prod.mk.injEq] at lookup
    obtain ⟨eq,pair⟩ := lookup
    obtain ⟨pointer,_⟩ := Prod.mk.inj pair
    subst q ref
    obtain ⟨next,post⟩ := action.correct c.cover old (Tie.Flags.empty _) st legal fresh gone
    intro x hx ne
    have id := post.stable x hx ne
    rw [post.valid.ready.2.2,st.ready.2.2,comm,retired] at id
    exact id

theorem rim (fits : I.points⊆c.domain) (shown : p∈I.visible) :
    before_∈(src_).visible ∧ before_≠p ∧ after_∈(src_).visible ∧ after_≠p := by
  have nd := Tie.Book.nodup src_
  rw [c.bracket.visible fits] at nd ⊢
  have cut : (before_::I.visible++[after_]).Nodup := by
    simp only [Rim.Frame.visible,Rim.Ends.wrap] at nd
    exact (List.nodup_cons.mp (List.nodup_append.mp
      (List.nodup_cons.mp (List.nodup_append.mp nd).1).2).1).2
  have ne := (List.nodup_cons.mp cut).1
  have other := (List.nodup_append'.mp (List.nodup_cons.mp cut).2).2.2
  refine ⟨?_,fun e => ne (List.mem_append_left _ (e ▸ shown)),?_,
    fun e => other shown (List.mem_singleton.mpr e.symm)⟩ <;>
    simp [Rim.Frame.visible,Rim.Ends.wrap]

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
