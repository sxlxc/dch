module

public import DCH.Merger.Machine.ScanPivotNativeHostLaunch
public import DCH.Machine.FramedCalls
import Mathlib.Tactic

/-! A full injection of one coded manager next to an unmodified caller suffices for the projections read by the linking program. No input-dependent pointer translation is run by the code. -/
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

theorem projected_read (e : Embeds φ frame h k) {w : Word} {f : Fin 9}
    (old : FingerTree.Code.read h i f=some w) :
    FingerTree.Code.read k (φ i) f=some (HeapFrame.word φ w) := by
  obtain ⟨r,lk,rfl⟩ := FingerTree.Code.fetch old
  simp [FingerTree.Code.read,e.localRow _ _ lk]

theorem projected_detail (e : Embeds φ frame h k) : Detail h φ k :=
  ⟨⟨φ.injective,fun _ _ _ _ h => projected_read e h⟩,
    fun _ _ h => projected_read e h,fun _ _ _ _ h => projected_read e h,fun _ _ _ _ h => projected_read e h⟩

structure ActiveKeys (frame : Storage) (dir l r : ℕ) (A B : List Cell) (loc : Point → ℕ) : Prop where
  root : ∀i∈[dir,l,r],i∈frame.keys
  shell : ∀z∈A++B,z.addr∈frame.keys
  handle : ∀q∈(A++B).map Cell.point,loc q∈frame.keys

theorem keys_active (stored : Stored D dir l r A B I loc frame) : ActiveKeys frame dir l r A B loc := by
  obtain ⟨_,v⟩ := stored.1.index
  constructor
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact Retained.read_live (v.directory.header false)
    · exact Retained.read_live (v.directory.parent false)
    · exact Retained.read_live (v.directory.parent true)
  · intro z hz
    rcases List.mem_append.mp hz with a | b
    · exact Retained.read_live (Chain.hasPayload v.roots.leftSource.cells a).1
    · exact Retained.read_live (Chain.hasPayload v.roots.rightSource.cells b).1
  · intro q hq
    exact Retained.read_live (v.refs q hq).1.choose_spec.primary

theorem active_image (e : Embeds φ frame h k) (old : ActiveKeys frame dir l r A B loc) :
    Image h φ k dir l r A B loc := by
  refine ⟨projected_detail e,fun i m => ⟨fun hit => e.separate i m (old.root _ hit),?_,?_⟩,
    fun i m => e.member m⟩
  · intro hit
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
    exact e.separate _ m (eq ▸ old.shell z hz)
  · intro hit
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
    exact e.separate _ m (eq ▸ old.handle z.point (List.mem_map_of_mem hz))

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
