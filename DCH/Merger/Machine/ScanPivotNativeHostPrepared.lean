module

public import DCH.Merger.Machine.ScanPivotNativeHostBegin
import Mathlib.Tactic

/-! The assumptions for the loop follow from source representation and the unchanged prefix. This proof handles arbitrary insertions, deletion, and endpoint replacements. -/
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

def Apart (base : Storage) (ρ : ℕ → ℕ) (dir l r : ℕ)
    (A B : List Cell) (loc : Point → ℕ) :=
  ∀i∈base.keys,ρ i∉[dir,l,r] ∧ ρ i∉(A++B).map Cell.addr ∧
    ρ i∉(A++B).map (loc ∘ Cell.point)

theorem source_key (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (hit : q∈I.side d) : source c v₀ d q∈(heap_).keys := by
  obtain ⟨_,_,st,_⟩ := state
  have present : c.code.cell ∅ d q∈(pad_).side d := by
    rw [st.ready.1]
    exact Bordered.padded _ (row fits hit)
  obtain ⟨u,one,_,_⟩ := st.ready.2.1.base_record present
  change (heap_).lookup (source c v₀ d q)=some u at one
  exact Finmap.mem_keys.mpr (Finmap.lookup_isSome.mp (by rw [one];rfl))

theorem prepared (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (lay : Detail heap_ ρ w.heap)
    (bounds : Bounds w.heap dir (link_ before_) (link_ after_))
    (stage : Staged w I dir l r A B loc seen) (apart : Apart heap_ ρ dir l r A B loc)
    (prior : w.regs 7=Publish.encode shell_ left.getLast?)
    (after : w.regs 8=nextAt (right.map shell_) .nil)
    (back : Back w.heap link_ loc left) (cut : I.side d=left++arc++right) :
    Ready ⟨w.regs,w.heap⟩ d file_ arc ∧ Protected file_ arc dir l r A B loc := by
  obtain ⟨j,pre,at_⟩ := begin_ state fits dis lay bounds stage prior back cut
  obtain ⟨front,valid,rows⟩ := compact stage d
  obtain ⟨left_,part⟩ := lane front cut
  obtain ⟨right_,part'⟩ := lane (band state d lay) cut
  rw [←after] at left_ part
  have hit (q) (m : q∈arc) : q∈I.side d := cut ▸ List.mem_append_left _ (List.mem_append_right _ m)
  have step (q) (m : q∈arc) := lookup state fits dis lay (Bordered.padded _ (hit q m))
  have index (q) (m : q∈arc) : q∈(A++B).map Cell.point := by
    rw [List.map_append,stage.left,stage.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp (Tie.side_in (hit _ m))).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  have unique : arc.Nodup := by
    have all_ : (I.side d).Nodup := valid.of_map _
    rw [cut] at all_
    exact (List.nodup_append.mp (List.nodup_append.mp all_).1).2.1
  have guard : Protected file_ arc dir l r A B loc :=
    fun q m => apart _ (source_key state fits (hit _ m))
  refine ⟨⟨_,_,_,_,pre,at_,right_,left_,part,part',?_,?_,?_,?_,?_⟩,guard⟩
  · intro q hq
    obtain ⟨_,two,zero,scalar⟩ := step q hq
    exact ⟨(rows _ (hit _ hq)).1,two,zero,Retained.read_live scalar,
      Retained.read_live (stage.refs _ (index _ hq)).2.2.1⟩
  · intro q hq
    rw [cut,List.map_append,List.map_append] at valid
    have no := (List.nodup_append'.mp valid).2.2 (List.mem_append_right _ (List.mem_map_of_mem hq))
    change Word.ptr (shell_ q)≠w.regs 8
    rw [after]
    cases right with
    | nil => exact Word.noConfusion
    | cons x xs =>
      intro eq
      exact no (List.mem_cons.mpr (.inl (Word.ptr.inj eq)))
  · intro q hq x hx
    constructor
    · intro eq;apply (guard _ hx).2.1
      rw [←eq];exact (rows _ (hit _ hq)).2
    intro eq
    have here := (step q hq).2.2.1
    change peer_ q=base_ x at eq
    rw [eq,(step x hx).2.2.2] at here;simp at here
  · exact unique.map_on (fun _ ha _ hb eq =>
      Tagged.equal state fits (hit _ ha) (hit _ hb) (lay.inj eq))
  exact unique.map_on (fun _ ha _ hb => stage.unique _ (index _ ha) _ (index _ hb))

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
