module

public import DCH.Merger.Machine.ScanPivotNativeHostCache
import Mathlib.Tactic

/-! The charge for newly stored pointers comes entirely from the insertion interval. Every other row is reused in place. -/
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

structure Partial (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (ρ : ℕ → ℕ) (h : Storage) (I : Inputs) (dir l r : ℕ) (A B : List Cell)
    (loc : Point → ℕ) (arc : List Point) : Prop where
  lay : Detail v₀.core.raw.store.source.heap ρ h
  apart : Apart v₀.core.raw.store.source.heap ρ dir l r A B loc
  bounds : Bounds h dir (ρ (address c v₀ I c.outer.inner.left)) (ρ (address c v₀ I c.outer.inner.right))
  front : ∀d,∀q∈I.side d,q∉arc →
    FingerTree.Code.read h (ρ (source c v₀ d q)) 2=some (.ptr (loc q))
  back : ∀q∈I.points,q∉arc →
    FingerTree.Code.read h (loc q) 7=some (.ptr (ρ (address c v₀ I q)))

theorem closed (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (stage : Staged w I dir l r A B loc seen)
    (partial_ : Partial c v₀ ρ w.heap I dir l r A B loc arc)
    (inside : ∀q∈arc,q∈I.side d)
    (e : Tied w.heap k file_ arc) :
    Cache c v₀ ρ k I dir l r A B loc := by
  have lay := partial_.lay
  have same i j (n : j≠2) (m : j≠7) := e.frame i j (.inl n) (.inl m)
  have own (q) (hq : q∈I.points) : q∈(A++B).map Cell.point := by
    rw [List.map_append,stage.left,stage.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  have field (i) (x) (hit : FingerTree.Code.read w.heap i 0=some (.ptr x)) :
      i∉arc.map (file_).base := by
    intro mem
    obtain ⟨q,m,eq⟩ := List.mem_map.mp mem
    change base_ q=i at eq
    have scalar := (lookup state fits dis lay (Bordered.padded _ (inside _ m))).2.2.2
    rw [←eq,scalar] at hit;simp at hit
  have stable : Detail heap_ ρ k := by
    refine ⟨⟨lay.inj,?_⟩,fun _ _ x => (same _ _ (by decide) (by decide)).trans (lay.scalar _ _ x),?_,?_⟩
    · intro i f j hf old
      exact (same _ _ (by rcases hf with rfl|rfl <;> decide)
        (by rcases hf with rfl|rfl <;> decide)).trans (lay.ptr i f j hf old)
    · intro i f j hf old
      exact (same _ _ (by rcases hf with rfl|rfl|rfl <;> decide)
        (by rcases hf with rfl|rfl|rfl <;> decide)).trans (lay.more i f j hf old)
    intro i b j old other
    exact (e.frame _ _ (.inr (field _ _ (lay.ptr _ _ _ (.inl rfl) old))) (.inl (by decide))).trans
      (lay.shell i b j old other)
  have header : dir∉arc.map (file_).user := by
    intro m
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp m
    exact (stage.privateHeaders _ (own _ (Tie.side_in (inside _ hq)))).2.2 eq
  refine ⟨stable,partial_.apart,⟨(same _ _ (by decide) (by decide)).trans partial_.bounds.1,
    (e.frame _ _ (.inl (by decide)) (.inr header)).trans partial_.bounds.2⟩,?_,?_⟩
  · intro g q hq
    by_cases born : q∈arc
    · obtain rfl := Bordered.owner dis hq (inside _ born)
      exact e.front _ born
    apply (e.frame _ _ (.inr ?_) (.inl (by decide))).trans (partial_.front _ _ hq born)
    intro mem
    obtain ⟨x,m,eq⟩ := List.mem_map.mp mem
    exact born (Tagged.equal state fits (inside _ m) hq (lay.inj eq) ▸ m)
  intro q hq
  by_cases born : q∈arc
  · exact e.back _ born
  apply (e.frame _ _ (.inl (by decide)) (.inr ?_)).trans (partial_.back _ hq born)
  intro mem
  obtain ⟨x,m,eq⟩ := List.mem_map.mp mem
  exact born (stage.unique x (own _ (Tie.side_in (inside _ m))) q (own _ hq) eq ▸ m)

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
