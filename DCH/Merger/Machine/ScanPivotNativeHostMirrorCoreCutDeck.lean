module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutLabel
import Mathlib.Tactic

/-! The stored private tape represents the active model for its selected orientation. Relocation transports shell labels and marker-table reads along the actual injective address map. -/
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

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

variable {δ : Tie.Dust} {caller : Mem}

namespace Core

open ClippedLookup Overlay ApplyShortcuts SpliceView

local notation "initial_" => List.toFinset (Inputs.side I d)
local notation "fixed_" => List.toFinset (Inputs.side I (!d))
local notation "nextSide_" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
local notation "occupied_" => (footprint home_ lh_ rh_ al_ br_ handles_)
variable {H : Finset Shortcut} {marks : List MarkedVertex}

open EqualityIndex BridgeCode.CertificateDifference

structure Deck (w : Direct.Active I) (φ : Names) (h : Storage) (d : Bool) where
  model : Direct.Model I d (I.side (!d)).toFinset
  elapsed : ℕ
  chosen : Direct.Select w d model elapsed
  proof : Interpretation model
  valid : proof.Valid
  store : Archive w.source φ h d model.G proof.slab.marks
  ranges : store.idx.guards=proof.slab.ranges
  gets : store.idx.get=proof.slab.get

def localMark (φ : Names) (m : ℕ→Option MarkedVertex) := m ∘ Function.invFun φ

def localNames (φ : Names) (v : EdgeNames) : EdgeNames := v.map fun x => (φ x.1,φ x.2)

theorem relocated_mark (φ : Names) {table : ℕ→Option MarkedVertex}
    (valid : MarkTable xs marks table) :
    MarkTable (xs.map (cell φ)) marks (localMark φ table) := by
  intro a m
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,hit,rd,pt⟩ := valid x mem
  exact ⟨z,hit,(congrArg table (Function.leftInverse_invFun φ.injective x.addr)).trans rd,pt⟩

theorem relocated_names (φ : Names) {v : EdgeNames} (valid : NamesAt xs q v) :
    NamesAt (xs.map (cell φ)) q (localNames φ v) := by
  rintro a b ⟨pre,tail,eq,rfl⟩ mem
  obtain ⟨front,rest,shape,_,rest_⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨x,back,eq',rfl,rfl⟩ := List.map_eq_cons_iff.mp rest_
  have endpoint : Sweep.tip (cell φ x) (back.map (cell φ))=cell φ (Sweep.tip x back) := by
    cases back <;> rfl
  rw [endpoint] at mem ⊢
  rw [valid x (Sweep.tip x back) ⟨front,back,by rw [shape,eq'],rfl⟩ mem]
  rfl

variable {manager : Direct.Active I}

theorem Deck.inputs (deck : Deck manager φ h d) (valid : manager.Valid) :
    let u := deck.proof.slab
    MarkTable (relocated φ manager.source d) u.marks (localMark φ u.markAt) ∧
    List.Forall₂ (NamesAt (relocated φ manager.source d)) (UpperChain (discretize initial_ deck.model.G))
      (u.labels.map (localNames φ)) := by
  have same := (deck.chosen.correct valid).2.1
  have cells_ : relocated φ manager.source d=(cells d deck.model.source.A deck.model.source.B).map (cell φ) := by
    rw [same];cases d <;> rfl
  dsimp only
  rw [cells_]
  refine ⟨relocated_mark φ deck.valid.rep.pivots,?_⟩
  have rel {ys labels} (v : List.Forall₂ (NamesAt (cells d deck.model.source.A deck.model.source.B)) ys labels) :
      List.Forall₂ (NamesAt ((cells d deck.model.source.A deck.model.source.B).map (cell φ))) ys
        (labels.map (localNames φ)) := by
    induction v with
    | nil => exact .nil
    | cons a _ ih => exact .cons (relocated_names φ a) ih
  exact rel deck.valid.rep.labels

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
