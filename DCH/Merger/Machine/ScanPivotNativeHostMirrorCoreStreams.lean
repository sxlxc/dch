module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCorePlan
import Mathlib.Tactic

/-! The linear owner sweep and clipped chain reconstruction produce exactly the selected interpretation. -/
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

private theorem determined {a b : List MarkedVertex}
    (a₀ : ∀v∈a,v.Valid H) (b₀ : ∀v∈b,v.Valid H)
    (same : a.map MarkedVertex.p=b.map MarkedVertex.p) : a=b := by
  induction a generalizing b with
  | nil => simpa using same.symm
  | cons v vs ih =>
    cases b with
    | nil => simp at same
    | cons w ws =>
      obtain ⟨point,rest⟩ := List.cons.inj same
      have left := a₀ _ List.mem_cons_self
      have right := b₀ _ List.mem_cons_self
      have owners : v.owner=w.owner := by
        apply Option.ext
        intro k
        exact (left k).trans (by rw [point]; exact (right k).symm)
      exact congrArg₂ List.cons (by cases v;cases w;exact congrArg₂ MarkedVertex.mk point owners)
        (ih (fun _ m => a₀ _ (.tail _ m)) (fun _ m => b₀ _ (.tail _ m)) rest)

variable {a₀ : Plan manager d}

def Plan.scan (a : Plan manager d) :=
  cutOwners a.model.moving.store.ranges (I.side d)

theorem Plan.streams (a : Plan manager d) (valid : manager.Valid) :
    a.scan.1=a.proof.slab.marks ∧
    a.model.panel.clipped.ret=UpperChain (discretize initial_ a.model.G) ∧
    a.model.panel.clipped.ret.length≤6*(I.side d).length ∧
    a.model.moving.store.ranges.length≤(I.side d).length ∧
    a.elapsed+a.scan.2+a.model.panel.clipped.time≤213*(I.side d).length+21 := by
  obtain ⟨ok,_,_,_,time⟩ := a.chosen.correct valid
  have points := ok.panel.legal.side_canonical d
  have tab := a.valid.rep.marks
  have owner := tab.geometry
  have cost := tab.extents.mark (I.side d) points
    (fun k m => ⟨owner.effective _ m,owner.localCut _ m⟩) owner.separate
  obtain ⟨list_,n,bill⟩ := ok.panel.clipped
  have size := Switch.extent_count tab.extents owner.effective
  rw [←points] at size
  have bound : a.scan.2≤3*(I.side d).length+2*a.proof.slab.ranges.length := cost.2
  exact ⟨determined cost.1.owners owner.owners (cost.1.points.trans owner.points.symm),list_,n,
    size,by omega⟩

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
