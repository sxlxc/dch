module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreLoaded
import Mathlib.Tactic

/-! Reach the direct sample or both ends of the owning shortcut from the source room. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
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



open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)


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

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

variable {δ : Tie.Dust} {caller : Mem}

open ClippedLookup Overlay ApplyShortcuts SpliceView

local notation "initial_" => List.toFinset (Inputs.side I d)
local notation "fixed_" => List.toFinset (Inputs.side I (!d))
local notation "nextSide_" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
local notation "occupied_" => (footprint home_ lh_ rh_ al_ br_ handles_)
variable {H : Finset Shortcut} {marks : List MarkedVertex}

open EqualityIndex BridgeCode.CertificateDifference

variable {manager : Direct.Active I}

namespace Plan
variable {a₀ : Plan manager d} {v₁ : MarkedVertex} {g₁ : CutGuard} {k₁ : Shortcut}
local notation "cuts_" => (a₀.model.G)
local notation "board_" => (a₀.proof.slab)
local notation "path_" => (UpperChain (discretize initial_ cuts_))
local notation "side_" => (manager.source)
local notation "foot_" => (footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
  (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ side_))

variable {id : Map} {edges : Incidents} {atlas : Atlas I (relocated φ manager.source)}
local notation "pub_" => (locate (book φ side_))
local notation "atRoom_" => (fun p => roomsAt φ side_ p true)

structure Seated (a : Plan manager d) (φ : Names) (h : Storage) (id : Map)
    (edges : Incidents) : Prop where
  rows : Loaded h id (a.layout id edges)
  reference : ∀v∈a.proof.slab.marks,read h (roomsAt φ manager.source v.p true) 8=some (.ptr (id (.binding v.p)))
  private_ : ∀i∈a.labels,id i∉footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
    (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ manager.source)

def Seated.mark (z : Seated a₀ φ h id edges) (v : MarkedVertex) (m : v∈a₀.proof.slab.marks) :
    ClippedLookup.Mark h d (atRoom_ v.p) v a₀.proof.slab.get (id ∘ Label.guard) (id ∘ Label.sample) where
  book := id (.binding v.p)
  record := id (.record v.p)
  reference := z.reference _ m
  entry := by
    unfold FingerTree.Code.read
    rw [z.rows.parts.2.2.2 v m]
    simp [bookRow]
  owner := by
    unfold FingerTree.Code.read
    rw [z.rows.parts.2.2.1 v m]
    rfl
  column := by
    unfold FingerTree.Code.read
    rw [z.rows.parts.2.2.1 v m]
    rfl
  direct := by
    intro eq
    unfold FingerTree.Code.read
    rw [z.rows.parts.2.2.1 v m]
    simp [recordRow,eq]
  ends := by
    intro k o
    obtain ⟨g,gm,rfl⟩ := (a₀.valid.rep.marks.extents.members k).mp (owned m o)
    dsimp only [Function.comp_apply]
    rw [a₀.valid.rep.marks.handles g gm]
    refine ⟨1,one_pos,?_⟩
    unfold FingerTree.Code.read
    rw [z.rows.parts.2.1 g gm,mul_one]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem Seated.away (z : Seated a₀ φ h id edges) (port : Portal side_ φ h atlas)
    (v : MarkedVertex) (m : v∈a₀.proof.slab.marks) :
    ∀i∈(z.mark v m).rows,i∉foot_ := by
  intro i mem
  simp only [ClippedLookup.Mark.rows,List.mem_append,List.mem_cons,List.not_mem_nil,
    List.mem_map,Option.mem_toList] at mem
  rcases mem with (rfl|rfl|rfl|bad)|⟨k,o,rfl⟩
  · refine port.private_ v.p ?_ true
    have here := marked port.ready.legal m
    rw [List.map_append,port.ready.left,port.ready.right]
    cases d
    · exact List.mem_append_left _ here
    exact List.mem_append_right _ here
  · refine z.private_ (.binding v.p) ?_
    exact List.mem_append_right _ (List.mem_map_of_mem m)
  · refine z.private_ (.record v.p) ?_
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))
  · contradiction
  obtain ⟨g,gm,rfl⟩ := (a₀.valid.rep.marks.extents.members k).mp (owned m o)
  refine z.private_ (.guard g.cut) ?_
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem gm)))

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
