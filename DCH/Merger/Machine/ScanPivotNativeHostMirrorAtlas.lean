module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorRows
import Mathlib.Tactic

/-! Relocating the two source lists also relocates the incident atlas. These are proof indices for actual descriptor and lost-equality fields. -/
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

def payload (φ : Names) (u : Capture.Data) : Capture.Data :=
  ⟨cell φ u.facing,cell φ u.other,cell φ u.contact⟩

def sides (φ : Names) (chains : Bool → List Cell) (d : Bool) := (chains d).map (cell φ)

def atlas (φ : Names) (A : Atlas I chains) : Atlas I (sides φ chains) where
  data p d := (A.data p d).map (Mirror.payload φ)
  genuine := by
    intro d z m b a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨f,g,t⟩ := A.genuine _ _ hx b y hy
    exact ⟨f,g,t⟩
  members := by
    intro d z m b a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨f,g,t⟩ := A.members _ _ hx b y hy
    exact ⟨List.mem_map_of_mem (f:=cell φ) f,List.mem_map_of_mem (f:=cell φ) g,
      List.mem_map_of_mem (f:=cell φ) t⟩
  covers := by
    intro d z m b q o u v
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,hy,same⟩ := A.covers _ _ hx b q o u v
    exact ⟨payload φ y,by exact Option.map_eq_some_iff.mpr ⟨_,hy,rfl⟩,same⟩

theorem View.positions (e : View h φ k) {r : Bool → ℕ} {a : Bool → Option Capture.Data}
    (stored : Capture.Slots h i r a) :
    Capture.Slots k (φ i) (φ ∘ r) (fun d => (a d).map (Mirror.payload φ)) := by
  refine ⟨e.get _ _ _ (.inl (by decide)) stored.first,
    e.get _ _ _ (.inl (by decide)) stored.second,?_,?_⟩
  · intro d none
    exact e.get _ _ _ (.inl (by decide)) (stored.empty d (Option.map_eq_none_iff.mp none))
  intro d x used
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp used
  have base := stored.used d y hy
  exact ⟨e.get _ _ _ (.inl (by decide)) base.edit,e.get _ _ _ (.inl (by decide)) base.keep,
    e.get _ _ _ (.inr ⟨_,base.edit⟩) base.target⟩

theorem View.atlas (e : View h φ k) {a : Atlas I chains}
    (arcs : a.Stored h loc room) (cells_ : ∀d,∀x∈chains d,HasPayload h x) :
    (atlas φ a).Stored k (φ ∘ loc) (fun p => φ ∘ room p) := by
  constructor
  · intro d z m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact e.positions (arcs.slots d x hx)
  intro d z m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact e.get _ _ _ (.inr ⟨_,(cells_ d _ hx).1⟩) (arcs.backlink _ _ hx)

def incidences (φ : Names) (slots : Bool → Point → Bool → Option ℕ) (d : Bool) (p : Point)
    (b : Bool) := (slots d p b).map φ

theorem View.incidence (e : View h φ k) (old : EqualityFields h room slots chains) :
    EqualityFields k (fun p => φ ∘ room p) (incidences φ slots) (sides φ chains) := by
  intro d z m b
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  have read := e.get _ _ _ (.inl (by cases d <;> cases b <;> decide)) (old d x hx b)
  unfold incidences
  change _=some (BridgeCode.name ((slots d x.point b).map φ))
  cases eq : slots d x.point b <;> rw [eq] at read <;> exact read

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
