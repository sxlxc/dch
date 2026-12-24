module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreEquipped
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreLaunch
public import DCH.Merger.Machine.ScanPivotNativeHostPlaced
import Mathlib.Tactic

/-! Link the public merger to the coded source in a disjoint heap region and install both certified search indexes. -/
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

/-- The public report has been transferred. The permanent caller rows
and the coded source use disjoint allocation names in the launch trace. -/
def joined (s : Local) (v : Labelled.Manager c.inner) : Local :=
  seated s v.core.raw.store.source.heap v.core.raw.store.source.root

local notation "shift_" => (HeapFrame.shift s.heap)
local notation "count_" => (I.left.length+I.right.length)

structure BoundSource (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (s : Local) (D : Physical.Directory) (dir l r : ℕ) (A B : List Cell)
    (I : Inputs) (loc : Point→ℕ) (k : Storage) (cost : ℕ) where
  mid : Local
  bill : ℕ
  run : launch.Runs (joined (c:=c) s v₀) mid (16*(I.left.length+I.right.length)+90)
    (v₀.core.raw.store.source.heap.keys.card+s.size)
  size : mid.size=v₀.core.raw.store.source.heap.keys.card+s.size
  active : Mirror.Resident v₀.core.raw.store.source (HeapFrame.shift s.heap) mid.heap
  house : Housing c v₀ (HeapFrame.shift s.heap) D dir l r A B I loc mid.heap
  indexes : Born c v₀ (HeapFrame.shift s.heap) mid.heap k bill
  charge : cost=16*(I.left.length+I.right.length)+90+bill

theorem bind_source (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (dis : exclusive I)
    (store : Stored D dir l r A B I start s.heap) (root : s.reg 9=.ptr dir)
    (apart : ∀d,headers l r d≠dir) :
    ∃k cost,Nonempty (BoundSource c v₀ s D dir l r A B I start k cost) ∧
      Equipped c v₀ shift_ D dir l r A B I start name k ∧
      cost≤7971*count_+129162 ∧ k.keys.card≤s.size+94*count_+1519 := by
  obtain ⟨u,run,keys,res,base⟩ := Core.launch_runs
    (s:=joined (c:=c) s v₀) state fits dis store (HeapFrame.embed_place _ _) root rfl apart
  have size : u.size=(heap_).keys.card+s.size := (congrArg Finset.card keys).trans (HeapFrame.place_size _ _)
  obtain ⟨k,t,⟨b⟩,paid,space⟩ := born_runs state fits base res
  refine ⟨k,_,⟨⟨u,t,run,size,res,base,b,rfl⟩⟩,b.equipped state fits dis base,?_,?_⟩
  · omega
  have live := source_size state
  change k.keys.card≤u.size+85*count_+1366 at space
  omega

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
