module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCapital
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSeparate
import Mathlib.Tactic

/-! From the input chains through the first public report to a heap ready for repair on either side. -/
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

/-- The two component creations and initialization of their shared
links, in order. The client takes the public report before link setup. -/
structure Assembly (c : Specialized.Setting) (D : Physical.Directory) (s : Local)
    (A B : List Cell) (I : Inputs) (k : Storage) where
  output : Local
  permanent : Memory
  root : ℕ
  left : ℕ
  right : ℕ
  items : List Item
  report : List Cell
  manager : CallResult (Labelled.Manager c.inner)
  fee : ℕ
  first : Init.create.Runs s output (Init.createCost (I.left.length+I.right.length) I.visible.length)
    (s.size+2*(I.left.length+I.right.length)+3)
  created : Init.Created D s output permanent I root left right A B items report
  internal : (Specialized.ops c).create I.left I.right manager
  bind : BoundSource c manager.state ⟨permanent.regs,permanent.heap⟩ D root left right A B I
    (locate items) k fee

variable {run : Assembly c D s A B I k}

namespace Assembly

def elapsed (a : Assembly c D s A B I k) :=
  Init.createCost (I.left.length+I.right.length) I.visible.length+a.manager.time+a.fee

def initial (a : Assembly c D s A B I k) := a.manager.state.phi+deposit (I.left.length+I.right.length)

def names (a : Assembly c D s A B I k) := HeapFrame.shift a.permanent.heap

def ready (a : Assembly c D s A B I k) :=
  Equipped c a.manager.state a.names D a.root a.left a.right A B I (locate a.items) (Tie.Book.first I) k

end Assembly

theorem assemble (legal : I.Legal) (fits : I.points⊆c.domain) (dis : exclusive I)
    (lhs : s.reg 0=head A) (rhs : s.reg 1=head B) (a : Chain s.heap 1 A) (b : Chain s.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right)
    (bases : BasesFrom D A B) :
    ∃k,∃v : Assembly c D s A B I k,v.ready ∧
      v.elapsed+v.initial ≤ initRate*(1+I.left.length+I.right.length) ∧
      k.keys.card≤s.size+95*(I.left.length+I.right.length)+1522 ∧
      s.size+2*(I.left.length+I.right.length)+3+v.manager.peak+(95*(I.left.length+I.right.length)+1522)
        ≤ s.size+initRate*(1+I.left.length+I.right.length) := by
  obtain ⟨t,m,dir,l,r,es,xs,first,apart,pub⟩ := Init.create_distinct legal lhs rhs a b nd pa pb bases
  obtain ⟨out,made⟩ := Specialized.create_total fits legal
  have tag := Port.first fits legal made
  let u : Local := ⟨m.regs,m.heap⟩
  obtain ⟨k,cost,⟨binding⟩,ok,bill,live⟩ := bind_source (s:=u) tag fits dis pub.merger
    pub.permanent.ready.roots.current apart
  have la : A.length=I.left.length := by simpa using congrArg List.length pa
  have lb : B.length=I.right.length := by simpa using congrArg List.length pb
  rw [la,lb] at first
  obtain ⟨paid,space⟩ := creation_bound fits legal made bill
  let v : Assembly c D s A B I k := ⟨t,m,dir,l,r,es,xs,out,cost,first,pub,made,binding⟩
  refine ⟨k,v,ok,?_,?_,?_⟩
  · rw [Nat.add_assoc _ out.state.phi] at paid
    exact paid
  · have cap : u.size≤s.size+A.length+B.length+3 := pub.permanent.space
    omega
  · have bound := Nat.add_le_add_left space s.size
    simp only [←Nat.add_assoc] at bound ⊢
    exact bound

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
