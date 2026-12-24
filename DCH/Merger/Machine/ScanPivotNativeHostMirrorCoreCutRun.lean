module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutPost
import Mathlib.Tactic

/-! Run the entire clipped roof update, including both short scans, rewiring of both wings and reclamation. The input geometric edit and the physical execution use the same cursor. -/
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

variable {splice : Mem}

theorem cut_runs (old : Archive W φ h d H marks)
    (post : SplicePost h splice I d p L home_ lh_ rh_ al_ br_ handles_ xs inc_)
    (legal : LegalReplace I d p L) :
    ∃v,(cut d).Runs splice v (cuttingRate*(1+L.length)) (splice.size+11*L.length+14) ∧
      Nonempty (CutPost old post v) := by
  obtain ⟨cur,wings,original,view,u,before,first,sz,changed,input,grow,⟨prep⟩,regs,nil_,zero,
      _,wing,live,⟨roof⟩,shape,split⟩ :=
    bounded_roof post old.portal.ready legal old.atlas old.portal.mixed old.portal.private_
      old.portal.unique marks old.rep old.idx old.equations old.samples
  let mid := centerPart (UpperChain (discretize nextSide_ H)) post.view.lowerColumn post.view.upperColumn
  have parts := cut_counts cur L wings.left wings.right mid split
  obtain ⟨v,last,size,⟨woven⟩,ports,pair,read_⟩ :=
    finish_window_frame (c:=mid) u wing roof live nil_ zero split
  obtain ⟨raw,core,width,md⟩ := parts
  have match_ := apply_correct cur L (original ▸ old.rep) (view ▸ post.valid) legal.shrinking
  have same : UpperChain (discretize nextSide_ (retain H (apply cur L).discard)) =
      UpperChain (discretize nextSide_ H) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,match_.2.2.1])
  have chain : UpperChain (discretize nextSide_ (retain H (apply cur L).discard)) =
      wings.left.reverse++mid++wings.right := by
    rw [same,shape,split];exact merge_lists ..
  let path : JoinedChain v before.heap.keys wings.left mid wings.right old.idx.loc :=
    ⟨woven.middle,woven.values,fun point mem hit => woven.private_ point mem (grow.1 hit),
      woven.samples,woven.exterior,woven.unique,woven.threads⟩
  refine ⟨v,(Routine.seq_runs 5 first last).mono ?_ ?_,
    ⟨⟨cur,original,view,wings,mid,by omega,rfl,md,changed,chain,before,prep,input,fun i lo =>
      (ports i lo).trans (regs i (by omega)),pair.1,pair.2,fun i live_ f a b =>
      (read_ i live_ (grow.1 live_) f a b).trans (grow.2 i live_ f),path⟩⟩⟩
  · exact (invoice_le d (N:=L.length) core md width raw).trans (quota_bound d L.length)
  · omega

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
