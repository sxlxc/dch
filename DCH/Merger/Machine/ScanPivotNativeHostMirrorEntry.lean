module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorAtlas
import Mathlib.Tactic

/-! Derive the full Remove input from the represented model projected into a caller heap. All four predecessor and successor links and both old equality slots are recovered by the posted program. -/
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

namespace Mirror
open HeapFrame (Names)
variable {φ : Names}

open BridgeCode.Capture
variable {chains : Bool → List Cell} {room : Point → Bool → ℕ} {slots : Bool → Point → Bool → Option ℕ}

variable {W : SourceImage I} {e z : Mem}
def strands (W : SourceImage I) := fun d => cells d W.A W.B

theorem View.source (v : View h φ k) {roots : Bool → ℕ}
    (old : SourceLinks h I loc chains) (live : ∀d,Thread h (roots d) (chains d)) :
    SourceLinks k I (φ ∘ loc) (sides φ chains) := by
  constructor
  · intro d
    unfold sides
    rw [List.map_map]
    exact old.points _
  · intro d z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact v.get _ _ _ (.inl (by cases d <;> decide)) (old.owner _ _ hx)
  intro d front x tail cut
  have wired : Thread k (φ (roots d)) (sides φ chains d) := v.thread (live d)
  rw [cut] at wired
  exact ⟨(Position.fromThread wired).before,(Position.fromThread wired).after_⟩

def readAt (φ : Names) (W : SourceImage I) := φ ∘ locate W.es
def roomsAt (φ : Names) (W : SourceImage I) := fun p => φ ∘ W.room p

structure Entry (W : SourceImage I) (φ : Names) (k : Storage) : Prop where
  ok : I.Legal
  live : ∀d,Thread k (φ (headers W.l W.r d)) (sides φ (strands W) d)
  owner : SourceLinks k I (readAt φ W) (sides φ (strands W))
  chain : Doubly k (I.visible.map (readAt φ W))
  mixed : (atlas φ W.atlas).Stored k (readAt φ W) (roomsAt φ W)
  lost : EqualityFields k (roomsAt φ W) (incidences φ W.slots) (sides φ (strands W))

theorem enter (rep : W.links) (old : W.cache) (v : View W.heap φ k) : Entry W φ k := by
  obtain ⟨_,ready⟩ := rep.ready
  have threads (d) : Thread W.heap (headers W.l W.r d) (strands W d) := by
    cases d
    · exact ready.roots.leftSource
    · exact ready.roots.rightSource
  have own : SourceLinks W.heap I (locate W.es) (strands W) := sources_of_ready ready
  refine ⟨ready.legal,fun d => v.thread (threads d),v.source own threads,?_,
    v.atlas rep.arcs (fun d x m => Chain.hasPayload (threads d).cells m),v.incidence old⟩
  unfold readAt
  rw [←List.map_map]
  exact v.doubly rep.shown

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
