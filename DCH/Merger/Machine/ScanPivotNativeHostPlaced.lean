module

public import DCH.Merger.Machine.ScanPivotNativeHostOverlay
import Mathlib.Tactic

/-! Execute launch on the same shared heap as the manager endpoint. Any previously executed manager routine may be lifted next to the caller using the same allocator and instruction count. -/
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

variable {raw : CallResult (Bordered.State c.inner)}
local notation "raw_" => Operations.replace (Bordered.ops c.inner) v₀.core.raw d (ref_ p) (L.map (c.code.cell ∅ d))

variable {P₀ : Routine 10 9} {K work peak : ℕ} {m₀ : Local}

open HeapFrame
variable {φ : Names} {frame : Storage}

theorem launch_overlay (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (initial : Stored D dir l r A B I loc frame)
    (plane : Embeds φ frame heap_ s.heap) (root : s.reg 9=.ptr dir)
    (coded : s.reg 6=.ptr (φ v₀.core.raw.store.source.root))
    (ne : ∀d,headers l r d≠dir) :
    ∃t,launch.Runs s t (16*(I.left.length+I.right.length)+90) ((heap_).keys.card+frame.keys.card) ∧
      t.heap.keys=s.heap.keys ∧ Housing c v₀ φ D dir l r A B I loc t.heap ∧
      (∀i∈frame.keys,i≠dir → i∉(A++B).map (loc ∘ Cell.point) →
        t.heap.lookup i=frame.lookup i) := by
  have ext : Extends frame s.heap := plane.callerRow
  obtain ⟨t,run,keys,home,off⟩ := launch_runs state fits dis (Init.Stored_copy initial ext)
    (active_image plane (keys_active initial)) (fun _ _ rd => projected_read plane rd) root coded ne
  refine ⟨t,run.mono le_rfl plane.card.le,keys,home,?_⟩
  intro i hi skip off_
  have safe (g) (q) (m : q∈I.side g) : i≠φ (source c v₀ g q) ∧ i≠loc q := by
    have mem : q∈(A++B).map Cell.point := by
      obtain ⟨_,v⟩ := initial.1.index
      rw [List.map_append,v.left,v.right]
      cases g
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ m
    refine ⟨fun eq => plane.separate _ (source_key state fits m) (eq ▸ hi),?_⟩
    intro eq
    apply off_
    rw [eq,←List.map_map]
    exact List.mem_map_of_mem mem
  rw [off _ (plane.external hi) skip safe]
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
  exact (plane.callerRow _ _ lk).trans lk.symm

def seated (s : Local) (source : Storage) (id : ℕ) : Local :=
  ⟨Function.update s.reg 6 (.ptr (shift s.heap id)),place s.heap source⟩

theorem launch_seated (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (initial : Stored D dir l r A B I loc s.heap)
    (root : s.reg 9=.ptr dir) (ne : ∀d,headers l r d≠dir) :
    ∃t,launch.Runs (seated s heap_ v₀.core.raw.store.source.root) t
      (16*(I.left.length+I.right.length)+90) ((heap_).keys.card+s.size) ∧
      t.size=(heap_).keys.card+s.size ∧ Housing c v₀ (shift s.heap) D dir l r A B I loc t.heap ∧
      (∀i∈s.heap.keys,i≠dir → i∉(A++B).map (loc ∘ Cell.point) → t.heap.lookup i=s.heap.lookup i) := by
  obtain ⟨t,run,keys,home,outside⟩ := launch_overlay
    (s:=seated s heap_ v₀.core.raw.store.source.root) state fits dis initial
    (embed_place _ _) root rfl ne
  exact ⟨t,run,(congrArg Finset.card keys).trans (place_size _ _),home,outside⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
