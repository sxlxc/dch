module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowStored
import Mathlib.Tactic

/-! Both phases start from the very same working slab. Use the old pivot rather than an anchor column to admit the inner-equality guard case. -/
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

variable {manager : Direct.Active I} {deck : Deck manager φ h d}

open Historical GuardIndex ReversePatch
variable {land : Landing deck p L after}
local notation "whole_" => (deck.model.arc.main)
local notation "other_" => (deck.model.arc.rev)
local notation "G_" => (deck.model.G)
local notation "K_" => (deck.model.K)
local notation "prior_" => (SiteEnd fixed_ initial_ G_)
local notation "later_" => (SiteEnd fixed_ nextSide_ G_)

open Reestablish WorkingGuard
variable {index : Directory deck} {searched : Mem} {chosen : Selected index land searched}
local notation "roof_" => (discretize nextSide_ G_)

local notation "srcCells_" => ((manager.source.A.map (cell φ))++(manager.source.B.map (cell φ)))
local notation "endNames_" => GuardIndex.ends (deck.model.arc.main.certs) (deck.model.arc.main.equalities)
local notation "addr_" => (deck.node index.addr)
local notation "box_" => (Selected.box chosen)
local notation "wings_" => land.result.wings

theorem Selected.interval (chosen : Selected index land searched) :
    land.post.view.old.1∈Set.Icc chosen.i.point.1 chosen.j.point.1 := by
  have low := chosen.left.bound (land.post.valid.old_left_link land.bounds.left).2.2.1
  have high := chosen.right.bound (neg_lt_neg (land.post.valid.old_right_link land.bounds.right).2.2.1)
  exact ⟨low.le,(neg_lt_neg_iff.mp high).le⟩

theorem Landing.window (land : Landing deck p L after) (legal : LegalReplace I d p L) :
    UpperChain roof_=land.result.wings.left.reverse++land.result.mid++land.result.wings.right ∧
      (∀q∈land.result.wings.left,q.1≤land.post.view.old.1) ∧ (∀q∈land.result.wings.right,land.post.view.old.1<q.1) ∧
      land.result.wings.left≠[] ∧ InnerSpan (UpperChain roof_) land.post.view.old.1 := by
  have br := land.bounds
  have edit := land.post.valid
  have old := edit.pivot_bounds
  have wings := Wings.default_transport edit legal.shrinking land.result.wings
  have left := (edit.old_left_link br.left).2.2.1
  have right := (edit.old_right_link br.right).2.2.1
  have lo := (owner_before false deck.model.arc.low).trans br.bracket.1
  have hi := br.bracket.2.trans (neg_le_neg_iff.mp (owner_before true deck.model.arc.high))
  have span (x : ℝ) (m : x∈Set.Icc land.left.1 land.right.1) : InnerSpan (UpperChain roof_) x :=
    (discretize_innerSpan _).mpr (br.domain x ⟨lo.trans m.1,m.2.trans hi⟩).2
  refine ⟨?_,?_,?_,?_,span _ ⟨left.le,right.le⟩⟩
  · rw [land.result.center,wings.1,wings.2]
    exact column_partition _ (upperChain_increasing _) (old.1.trans old.2)
  · intro q m
    have mem := List.mem_reverse.mpr m
    rw [wings.1] at mem
    exact (of_decide_eq_true (List.mem_filter.mp mem).2).le.trans old.1
  · intro q m
    rw [wings.2] at m
    exact old.2.trans_lt (of_decide_eq_true (List.mem_filter.mp m).2)
  obtain ⟨q,hit,early⟩ := (span _ ⟨le_rfl,(left.trans right).le⟩).1
  have inL : q∈land.result.wings.left.reverse := by
    rw [wings.1,lowerColumn,br.left];exact List.mem_filter.mpr ⟨hit,decide_eq_true early⟩
  intro empty
  simp [empty] at inL

def WindowCharge (chosen : Selected index land searched) := Bands.fee land.result.mid chosen.box

structure Rows (chosen : Selected index land searched) (t : Mem) where
  addr : Point → ℕ
  heap : t.heap=searched.heap
  found : Bands.Found t (UpperChain (discretize ((I.replace d p L).side d).toFinset deck.model.G)) chosen.box addr
  exterior : ∀p∈land.result.wings.left++land.result.wings.right,addr p=deck.store.idx.loc p
  held : ∀i : Reg,i.val<147 → t.reg i=searched.reg i

theorem Selected.read_window (chosen : Selected index land searched) (legal : LegalReplace I d p L) (v : StoredGuards index) :
    ∃t,(Bands.readWindow d).Runs searched t (WindowCharge chosen) searched.size ∧ Nonempty (Rows chosen t) := by
  obtain ⟨shape,left,right,has,span⟩ := land.window legal
  have start := (chosen.ports 147 (by decide)).trans land.result.leftPort
  have null := (chosen.ports 5 (by decide)).trans ((land.result.ports _ (by decide)).trans land.result.input.null)
  have z := (chosen.ports 19 (by decide)).trans ((land.result.ports _ (by decide)).trans land.result.input.zero)
  obtain ⟨t,addr,run,h,found,ext,keep⟩ := Bands.read_window searched after (chosen.pivot_input v) start
    chosen.heap land.result.joined (upperChain_increasing _) land.clip.clip.cursor span shape left right has
    chosen.first chosen.last (chosen.guard_column v chosen.left.record) (chosen.guard_column v chosen.right.record)
    chosen.interval null z
  exact ⟨t,run,⟨⟨addr,h,found,ext,keep⟩⟩⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
