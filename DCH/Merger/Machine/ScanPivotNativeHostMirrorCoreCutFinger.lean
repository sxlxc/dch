module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutRun
import Mathlib.Tactic

/-! Relate the physical owner lookup to the mathematical predecessor read used by the two-phase certificates. Both identify the same old finger even when the pivot has no surviving clipped vertex. -/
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

variable {splice : Mem} {old : Archive W φ h d H marks}
variable {post : SplicePost h splice I d p L (φ W.root) (φ W.l) (φ W.r)
  (W.A.map (cell φ)) (W.B.map (cell φ)) (book φ W) xs (incidences φ W.slots)}

theorem marked_unique (x y : ApplyShortcuts.Cursor) (L : List Point)
    (shape : x.chain=y.chain) (view : x.view L=y.view L) : x=y := by
  have width (a b : Option MarkedVertex) (e : a.map MarkedVertex.p=b.map MarkedVertex.p) :
      a.toList.length=b.toList.length := by cases a <;> cases b <;> simp_all
  have recover (a b : Option MarkedVertex) (e : a.toList=b.toList) : a=b := by
    cases a <;> cases b <;> simp_all
  have same : x.before.length=y.before.length := by
    simpa only [ApplyShortcuts.Cursor.view,List.length_map] using congrArg (fun v : SpliceView => v.prefixPart.length) view
  have l := width x.left y.left (congrArg SpliceView.leftEnd view)
  have r := width x.right y.right (congrArg SpliceView.rightEnd view)
  unfold ApplyShortcuts.Cursor.chain at shape
  obtain ⟨s₁,suf⟩ := List.append_inj shape (by simp only [List.length_append,List.length_cons,same,l,r])
  obtain ⟨s₂,right⟩ := List.append_inj s₁ (by simp only [List.length_append,List.length_cons,same,l])
  obtain ⟨s₃,center⟩ := List.append_inj s₂ (by simp only [List.length_append,same,l])
  obtain ⟨pre,left⟩ := List.append_inj s₃ same
  have le := recover _ _ left
  have re := recover _ _ right
  cases x;cases y
  simp only [List.cons.injEq] at center
  congr
  exact center.1

theorem Archive.index (old : Archive W φ h d H marks) :
    ApplyShortcuts.AddressIndex fixed_ initial_ H marks old.idx.guards old.idx.get :=
  ⟨old.rep,old.idx.index,old.idx.handles⟩

theorem CutPost.finger (done : CutPost old post after) (table : ℕ→Option MarkedVertex)
    (reads : MarkTable (cells d al_ br_) marks table) :
    ∃finger : Reestablish.Cursor (UpperChain (discretize initial_ H)) post.view.old.1,
      FoundClip (G:=H) post table old.idx.get finger ∧
      ∃u,((ClippedLookup.lookup d).code 5).Runs splice u 19 splice.size ∧ u.heap=splice.heap ∧
        u.reg 173=BridgeCode.name (finger.before.map old.idx.loc).head? ∧
        u.reg 174=BridgeCode.name (finger.after.map old.idx.loc).head? ∧
        SourceSplice.Links u.heap 1 (finger.before.map old.idx.loc) .nil ∧
        SourceSplice.Links u.heap 6 (finger.after.map old.idx.loc) .nil := by
  obtain ⟨f,found⟩ := post.read_clipped old.index reads
  have belongs : done.cursor.center∈marks := (congrArg (done.cursor.center ∈ ·) done.original).mp (by simp [ApplyShortcuts.Cursor.chain])
  have hit : done.cursor.center.p=post.view.old := congrArg SpliceView.old done.view
  obtain ⟨v,fr,run,heap,first,last,left,right,_⟩ :=
    from_room post splice rfl rfl post.ports.2.2.2.2.2.2.2.2.2.1 old.rep old.idx _ belongs (hit.trans post.old)
  let cast_ : Reestablish.Cursor (UpperChain (discretize initial_ H)) post.view.old.1 :=
    ⟨fr.before,fr.after,fr.repr,by rw [←hit];exact fr.lower,by rw [←hit];exact fr.upper⟩
  rw [cursor_unique f cast_] at found
  exact ⟨cast_,found,v,run,heap,first,last,left,right⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
