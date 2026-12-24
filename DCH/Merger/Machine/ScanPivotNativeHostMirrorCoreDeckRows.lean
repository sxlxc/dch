module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReferences
import Mathlib.Tactic

/-! Physical clip table. The two fields at 4 and 5 in a binding are reserved for incident guard links. -/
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

inductive Label
  | sample (p : Point)
  | guard (k : Shortcut)
  | binding (p : Point)
  | record (p : Point)

abbrev Map := Label → ℕ
abbrev Row := Fin 9 → Word
abbrev Entries := List (Label × Row)
abbrev Incidents := Point → Bool → Word

def chainRow (p : Point) (back ahead : Word) : Row := fun f => match f.val with
  | 1 => back
  | 3 => .scalar p.1
  | 4 => .scalar p.2
  | 5 => .scalar 1
  | 6 => ahead
  | _ => .nil

def threadRows (id : Map) : Word → List Point → Entries
  | _,[] => []
  | prev,p::ps => (.sample p,chainRow p prev (nextAt (ps.map (id ∘ Label.sample)) .nil))::
    threadRows id (.ptr (id (.sample p))) ps

def cutRow (id : Map) (g : CutGuard) : Row := fun f => match f.val with
  | 0 => .scalar (ClippedLookup.slope g.cut)
  | 1 => .scalar g.hi
  | 2 => .ptr (id (.sample (facePoint g.cut g.lo)))
  | 3 => .ptr (id (.sample (facePoint g.cut g.hi)))
  | 4 => .scalar (ClippedLookup.intercept g.cut)
  | 5 => .scalar (ClippedLookup.denominator g.cut)
  | 6 => .scalar 1
  | _ => .nil

def recordRow (id : Map) (v : MarkedVertex) : Row := fun f => match f.val with
  | 0 => .scalar v.p.1
  | 1 => BridgeCode.name (v.owner.map (id ∘ Label.guard))
  | 2 => if v.owner=none then .ptr (id (.sample v.p)) else .nil
  | _ => .nil

def bookRow (d : Bool) (id : Map) (edges : Incidents) (p : Point) : Row := fun f =>
  if f=sourceField d then .ptr (id (.record p)) else
  match f.val with
  | 4 => edges p false
  | 5 => edges p true
  | _ => .nil

def layout (a : Plan manager d) (id : Map) (edges : Incidents) : Entries :=
  threadRows id .nil (UpperChain (discretize initial_ a.model.G)) ++
  a.proof.slab.ranges.map (fun g => (.guard g.cut,cutRow id g)) ++
  a.proof.slab.marks.map (fun v => (.record v.p,recordRow id v)) ++
  a.proof.slab.marks.map (fun v => (.binding v.p,bookRow d id edges v.p))

def Loaded (h : Storage) (id : Map) (rs : Entries) :=
  ∀z∈rs,h.lookup (id z.1)=some z.2

variable {id : Map} {rs : Entries} {prev : Word} {edges : Incidents}

theorem threaded (stored : Loaded h id (threadRows id prev L)) :
    SourceSplice.Links h 6 (L.map (id ∘ Label.sample)) .nil ∧
    SourceSplice.Links h 1 (L.map (id ∘ Label.sample)).reverse prev ∧
    ∀p∈L,Sample h (id (.sample p)) p := by
  induction L generalizing prev with
  | nil => exact ⟨trivial,trivial,by simp⟩
  | cons p ps ih =>
    rw [threadRows] at stored
    have here := stored _ List.mem_cons_self
    dsimp only at here
    obtain ⟨fw,bw,tail⟩ := ih (prev:=.ptr (id (.sample p))) (fun _ m => stored _ (.tail _ m))
    refine ⟨⟨?_,fw⟩,?_,?_⟩
    · simp only [FingerTree.Code.read,Function.comp_apply]
      rw [here]
      rfl
    · rw [List.map_cons,List.reverse_cons,links_append]
      refine ⟨bw,?_,trivial⟩
      simp only [FingerTree.Code.read,Function.comp_apply]
      rw [here]
      rfl
    intro q m
    rcases List.mem_cons.mp m with rfl|mem
    · refine ⟨⟨q.1,q.2,1⟩,by simp [RayScan.Homogeneous.At],?_⟩
      unfold FingerTree.Code.read
      rw [here]
      exact ⟨rfl,rfl,rfl⟩
    exact tail q mem

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
