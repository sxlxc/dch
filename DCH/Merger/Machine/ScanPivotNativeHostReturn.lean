module

public import DCH.Merger.Machine.ScanPivotNativeHostPacket
import Mathlib.Tactic

/-! The native return preserves all old client rows and every coded field, except the newly linked coded bases and the two classes of changed compact handles. -/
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

local notation "codeNext_" => (out.state.core.raw.store.source.heap)
local notation "next_" => (address c out.state (I.replace d p L))
local notation "oldLink_" => (ρ ∘ address c v₀ I)
local notation "newLink_" => (ρ ∘ address c out.state (I.replace d p L))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

theorem Published.after (post : Published c v₀ ρ D dir l r A B I J d L loc w t)
    (state : Tagged c v₀ J name) (fits : J.points⊆c.domain)
    (stage : Staged w J dir l r A B loc seen)
    (old : ∀i∈(heap_).keys,ρ i∈w.heap.keys)
    (insert : ∀q∈L,q∈J.side d) :
    Housing c v₀ ρ D dir l r A B J loc t.heap ∧
      Transfer D t.heap (I.report J) (t.reg 0) (publicTable loc t.heap)
        (Housing c v₀ ρ D dir l r A B J loc) := by
  have live (i) (hi : i∈(heap_).keys) : ρ i∈t.heap.keys := by
    by_cases new_ : ρ i∈L.map (ρ ∘ source c v₀ d)
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp new_
      rw [←eq];exact Retained.read_live (post.mapped.front d _ (insert _ hx))
    have away (q) (hq : q∈J.points) : loc q≠ρ i := by
      have m : q∈(A++B).map Cell.point := by
        rw [List.map_append,stage.left,stage.right]
        exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)
      intro eq
      apply (post.mapped.apart i hi).2.2
      rw [←List.map_map,←eq]
      exact List.mem_map_of_mem m
    have skip : ρ i∉J.visible.map loc := by
      intro hit;obtain ⟨q,hq,e⟩ := List.mem_map.mp hit;exact away q (Tie.visible_point hq) e
    have not_ : ρ i∉L.map loc := by
      intro hit;obtain ⟨q,hq,e⟩ := List.mem_map.mp hit;exact away q (Tie.side_in (insert _ hq)) e
    rw [Finmap.mem_keys,←Finmap.lookup_isSome,post.frame _ (old _ hi) skip not_ new_]
    exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (old _ hi))
  exact ⟨⟨post.next,post.mapped,live⟩,transfer state fits stage old live post⟩

theorem outside {out : CallResult (Labelled.Manager c.inner)} (ready : SharedHandle.Creation.Ready a I dir l r A B es)
    (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (post_ : Published c out.state ρ D dir l r first_ second_ I target_ d L loc w t)
    (live : i∈a.heap.keys) (away : i∉owned dir l r A B es)
    (off : i∉L.map (ρ ∘ source c out.state d)) :
    t.heap.lookup i=a.heap.lookup i := by
  have frame := up.frame _ live away
  have present : i∈w.heap.keys := by
    rw [Finmap.mem_keys,←Finmap.lookup_isSome,frame]
    exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live)
  refine (post_.frame _ present ?_ ?_ off).trans frame
  · intro hit
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
    apply (away_row ready up live away).2.2
    rw [←List.map_map,←eq]
    exact List.mem_map_of_mem (up.historical.mem_visible hq)
  intro hit
  rw [←up.inserts] at hit
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  exact up.registered _ hc live

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
