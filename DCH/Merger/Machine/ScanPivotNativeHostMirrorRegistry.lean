module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorReady
import Mathlib.Tactic

/-! The actual copied packet can be spliced against this relocated ready state. Parent pointers live at the two headers. Every other source or bridge datum follows from the projected rows. -/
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
variable {W : SourceImage I} {entry after : Mem}

local notation "hidden_" => (v₀.core.raw.store.source)
local notation "tip_" => (c.code.top (c.outer.pad I) ∅ p)
local notation "data_" => (L.map (c.code.cell ∅ d))
local notation "bound_" => (φ (address c v₀ I p))

variable {α : Fin 185 → Word} {β : Fin 3 → Word} {P₁ : Routine 192 9}

def relocated (φ : Names) (W : SourceImage I) (d : Bool) :=
  cells d (W.A.map (cell φ)) (W.B.map (cell φ))

def book (φ : Names) (W : SourceImage I) := W.es.map (item φ)

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

theorem points (W : SourceImage I) (φ : Names) :
    (W.A.map (cell φ)++W.B.map (cell φ)).map Cell.point=(W.A++W.B).map Cell.point := by
  rw [←List.map_append,List.map_map];rfl

theorem footprint_image :
    footprint home_ lh_ rh_ al_ br_ handles_=
      (footprint W.root W.l W.r W.A W.B W.es).map φ := by
  have eq : (al_++br_).map Cell.base=((W.A++W.B).map Cell.base).map φ := by
    rw [←List.map_append,List.map_map,List.map_map];rfl
  have ids : (al_++br_).map Cell.addr=((W.A++W.B).map Cell.addr).map φ := ids_relocated ..
  simp only [footprint,book,List.map_cons,ids,eq,address_relocated,List.map_append]

structure Portal (W : SourceImage I) (φ : Names) (h : Storage) (a : Atlas I (relocated φ W)) : Prop where
  ready : SharedHandle.Creation.Ready (inside h (φ W.root)) I (φ W.root) (φ W.l) (φ W.r)
    (W.A.map (cell φ)) (W.B.map (cell φ)) (book φ W)
  chain : Doubly h (I.visible.map (locate (book φ W)))
  mixed : a.Stored h (locate (book φ W)) (roomsAt φ W)
  lost : EqualityFields h (roomsAt φ W) (incidences φ W.slots) (relocated φ W)
  private_ : ∀q∈(W.A.map (cell φ)++W.B.map (cell φ)).map Cell.point,∀g,
    roomsAt φ W q g∉footprint (φ W.root) (φ W.l) (φ W.r) (W.A.map (cell φ)) (W.B.map (cell φ)) (book φ W)
  unique : ∀q∈(W.A.map (cell φ)++W.B.map (cell φ)).map Cell.point,
    ∀x∈(W.A.map (cell φ)++W.B.map (cell φ)).map Cell.point,∀f g,roomsAt φ W q f=roomsAt φ W x g → q=x ∧ f=g

theorem relocate (rep : W.links) (eqs : W.cache) (v : View W.heap φ h)
    (up : parents h φ W.root W.l W.r) :
    ∃a,Portal W φ h a := by
  obtain ⟨_,ready⟩ := rep.ready
  have data := enter rep eqs v
  have side : sides φ (strands W)=relocated φ W := by funext g;cases g <;> rfl
  have eq (p) (m : p∈(W.A++W.B).map Cell.point) :
      locate handles_ p=readAt φ W p := locate_relocated φ ready m
  have arc : ∃a : Atlas I (relocated φ W),a.Stored h (readAt φ W) pre_ := by
    rw [←side];exact ⟨_,data.mixed⟩
  obtain ⟨a,arcs⟩ := arc
  have hit (d) (x) (mem : x∈relocated φ W d) : x.point∈(W.A++W.B).map Cell.point := by
    rw [←points W φ]
    exact List.mem_map_of_mem (Retained.side_in (d:=d) mem)
  refine ⟨a,table v ready up,?_,⟨?_,?_⟩,side ▸ data.lost,?_,?_⟩
  · have visible : I.visible.map (locate handles_)=I.visible.map (readAt φ W) :=
      List.map_congr_left fun _ hp => eq _ (points_of_ready ready (Tie.visible_point hp))
    rw [visible]
    exact data.chain
  · intro d x m;rw [eq _ (hit d x m)];exact arcs.slots _ _ m
  · intro d x m;rw [eq _ (hit d x m)];exact arcs.backlink _ _ m
  · rw [points,footprint_image]
    intro q hq g m
    obtain ⟨i,hi,same⟩ := List.mem_map.mp m
    exact rep.private_ q hq g (φ.injective same ▸ hi)
  rw [points]
  intro q hq x hx f g same
  exact rep.unique q hq x hx f g (φ.injective same)

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
