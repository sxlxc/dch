module

public import DCH.Merger.Machine.ScanPivotNativeHostProgram
import Mathlib.Tactic

/-! The single physical strike preserves hidden as well as visible coded references at all surviving source points, even when the edited side changes. -/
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

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

local notation "end_" => (rimStop c d)
local notation "rim_" => (rimSide c d)
local notation "peer_" => (ρ ∘ peer c v₀ d)
local notation "base_" => (ρ ∘ source c v₀ d)
local notation "shell_" => (shell w.heap d loc)
local notation "file_" => (File.mk shell_ peer_ base_ loc link_)

local notation "next_" => (address c out.state (I.replace d p L))
theorem stable (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I) (now : exclusive target_)
    (edit : LegalReplace I d p L) (gone : p∉L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out) :
    ∀g,∀x∈I.side g,x∈(target_).side g → next_ x=ref_ x := by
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
    obtain ⟨gate,ans,start_,strike,rfl⟩ := action
    cases start_ with
    | lower test => exact (test ((Labelled.owner_read c.cover old st legal.exposed).1.trans lead)).elim
    | same test =>
      have form := Labelled.patch_form c.code old (Tie.Flags.empty _) legal fresh gone
      rw [retired,prep] at form
      rw [(Labelled.load_spec ..).1,Labelled.mapped] at strike
      obtain ⟨next,post⟩ := Labelled.Strike.correct c.cover form st strike
      have save := post.stable
      rw [post.valid.ready.2.2,st.ready.2.2,comm] at save
      intro g x was is_
      have step := save _ (Tie.side_in (row fits was)) (Tie.side_in (row fit is_))
      unfold address
      rw [top fits dis (Bordered.padded _ was),top fit now (Bordered.padded _ is_)]
      exact step

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
