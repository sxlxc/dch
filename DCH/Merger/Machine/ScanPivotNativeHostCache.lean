module

public import DCH.Merger.Machine.ScanPivotNativeHostPrepared
import Mathlib.Tactic

/-! Associations cover hidden points as well as the visible boundary. This invariant permits the next operation to start at any surviving predecessor. -/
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

def Reverse (h : Storage) (name loc : Point → ℕ) (I : Inputs) :=
  ∀q∈I.points,FingerTree.Code.read h (loc q) 7=some (.ptr (name q))

structure Cache (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (ρ : ℕ → ℕ) (h : Storage) (I : Inputs) (dir l r : ℕ) (A B : List Cell)
    (loc : Point → ℕ) : Prop where
  lay : Detail v₀.core.raw.store.source.heap ρ h
  apart : Apart v₀.core.raw.store.source.heap ρ dir l r A B loc
  bounds : Bounds h dir (ρ (address c v₀ I c.outer.inner.left)) (ρ (address c v₀ I c.outer.inner.right))
  front : Forward c v₀ ρ h I loc
  back : Reverse h (ρ ∘ address c v₀ I) loc I

theorem Detail.pass {base : Storage}
    (lay : Detail base ρ h)
    (frame : ∀i∈base.keys,∀f z,FingerTree.Code.read h (ρ i) f=some z →
      FingerTree.Code.read k (ρ i) f=some z) : Detail base ρ k :=
  ⟨⟨lay.inj,fun _ _ _ hf rd => frame _ (Retained.read_live rd) _ _ (lay.ptr _ _ _ hf rd)⟩,
    fun _ _ rd => frame _ (Retained.read_live rd) _ _ (lay.scalar _ _ rd),
    fun _ _ _ hf rd => frame _ (Retained.read_live rd) _ _ (lay.more _ _ _ hf rd),
    fun _ _ _ rd other => frame _ (Retained.read_live rd) _ _ (lay.shell _ _ _ rd other)⟩

theorem Cache.finish (state : Tagged c v₀ J name) (fits : J.points⊆c.domain)
    (stage : Staged w J dir l r A B loc seen)
    (prior : Cache c v₀ ρ w.heap J dir l r A B loc)
    (done_ : Compact.Done D dir l r A B I J loc w t)
    (fresh : Back t.heap (ρ ∘ address c v₀ J) loc J.visible) :
    Cache c v₀ ρ t.heap J dir l r A B loc := by
  have frame (i) (off : i∉J.visible.map loc) (f) (z)
      (rd : FingerTree.Code.read w.heap i f=some z) :
      FingerTree.Code.read t.heap i f=some z := by
    rw [FingerTree.Code.read,done_.frame i (Retained.read_live rd) off]
    exact rd
  have preserve (j) (hit : j∈(heap_).keys) : ρ j∉J.visible.map loc := by
    intro mem
    obtain ⟨q,m,e⟩ := List.mem_map.mp mem
    apply (prior.apart j hit).2.2
    rw [←List.map_map,←e]
    exact List.mem_map_of_mem (stage.mem_visible m)
  have away : dir∉J.visible.map loc := by
    intro mem
    obtain ⟨_,m,e⟩ := List.mem_map.mp mem
    exact (stage.privateHeaders _ (stage.mem_visible m)).2.2 e
  refine ⟨prior.lay.pass (fun _ k => frame _ (preserve _ k)),prior.apart,
    ⟨frame _ away _ _ prior.bounds.1,frame _ away _ _ prior.bounds.2⟩,
    fun d q hq => frame _ (preserve _ (source_key state fits hq)) _ _ (prior.front d q hq),?_⟩
  intro q hq
  by_cases vis : q∈J.visible
  · exact fresh _ vis
  apply frame _ _ _ _ (prior.back _ hq)
  intro mem
  obtain ⟨x,m,e⟩ := List.mem_map.mp mem
  have own : q∈(A++B).map Cell.point := by
    rw [List.map_append,stage.left,stage.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  exact vis (stage.unique x (stage.mem_visible m) _ own e ▸ m)

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
