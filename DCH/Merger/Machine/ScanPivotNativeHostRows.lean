module

public import DCH.Merger.Machine.ScanPivotNativeHostPublish
import Mathlib.Tactic

/-! The reverse link is the actual coded locator in the finite representative. Reading its base requires no book lookup. -/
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

local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

def address (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (I : Inputs) (q : Point) : ℕ :=
  v₀.core.raw.store.loc (c.code.top (c.outer.pad I) ∅ q)

local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)

def Forward (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (ρ : ℕ → ℕ) (h : Storage) (I : Inputs) (loc : Point → ℕ) : Prop :=
  ∀d,∀q∈I.side d,FingerTree.Code.read h (ρ (source c v₀ d q)) 2=some (.ptr (loc q))

structure Plane (base : Storage) (ρ : ℕ → ℕ) (h : Storage) : Prop where
  inj : Function.Injective ρ
  ptr : ∀i f j,f=0 ∨ f=6 → FingerTree.Code.read base i f=some (.ptr j) →
    FingerTree.Code.read h (ρ i) f=some (.ptr (ρ j))

theorem pair (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (ok : I.Legal)
    (dis : exclusive I) (lay : Plane heap_ ρ h) (field : Forward c v₀ ρ h I loc)
    (vis : q∈I.visible) : Pair h (link_ q) (loc q) := by
  obtain ⟨_,book,st,_⟩ := state
  obtain ⟨d,own⟩ := Retained.visible_owned I vis
  have seen : q∈(src_).side d := Bordered.padded _ own
  have leader := Bordered.owner (unique fits dis)
    (Tie.leader_mem ∅ (Tie.side_in seen)) seen
  have marked := Labelled.marked (Tie.on_marks src_ ∅ d (Tie.on_mem ∅ seen)) c.code
  rw [Tie.mark_side] at marked
  have link := Bordered.link st.ready (((Specialized.allowed fits ok).domain c.code ∅).geometry c.cover).2 marked
  rw [st.ready.2.2] at link
  refine ⟨_,lay.ptr _ _ _ (.inl rfl) ?_,field _ _ own⟩
  simp only [address,Function.comp_apply,Tie.Coding.top,Tie.key,leader]
  exact link

theorem code_chain (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (ok : I.Legal) :
    (pad_).visible=c.inner.visible ((c.outer.visible I.visible).map (c.code.top src_ ∅)) := by
  obtain ⟨_,_,st,_⟩ := state
  have old := Specialized.allowed fits ok
  rw [st.ready.1,c.cover.visible (old.domain c.code ∅).within,
    c.code.visible old.subset old.guard,c.bracket.visible fits]

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
