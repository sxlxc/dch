module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardSlots
import Mathlib.Tactic

/-! Frame source navigation, equality-book addresses and the private guard rows through the entire clipped replacement. Only the clipped boundary links and the incident bridge word may change. -/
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

theorem CutPost.low_reg (done : CutPost old post after)
    (i : Reg) (low : i.val<100) (free : i∉[0,32,33,34,35,36,37]) :
    after.reg i=splice.reg i := by
  exact (done.ports i (by omega)).trans ((done.prepared.held i (by omega)).trans
    ((done.prepared.entry.ports i free).trans (done.prepared.low i low)))

theorem CutPost.new_rooms (done : CutPost old post after) {i : ℕ} (live : i∈splice.heap.keys) :
    i∉roomList (fun z => done.prepared.rooms z true) xs := by
  rintro hit
  obtain ⟨c,mem,id⟩ := List.mem_map.mp hit
  have cm : c∈post.chain d := by simp [SplicePost.chain,Capture.patched,mem]
  have coord : c.point∈(post.chain false++post.chain true).map Cell.point :=
    List.mem_map_of_mem (by cases d <;> first | exact List.mem_append_left _ cm | exact List.mem_append_right _ cm)
  have other : c.point∉(al_++br_).map Cell.point := by
    intro orig
    have rd := Retained.read_live (old.portal.ready.indexed.refs _ orig).2.2.1
    exact (post.freshHandles c mem).1 ((post.allHandles _ orig).1 ▸ rd)
  apply done.prepared.entry.freshAway c.point coord other true
  change done.prepared.rooms c.point true=i at id
  rw [id,done.prepared.heap]
  exact live

theorem CutPost.wings_old (done : CutPost old post after) (q : Point)
    (hit : q∈done.wings.left++done.wings.right) : q∈UpperChain (discretize initial_ H) := by
  rcases List.mem_append.mp hit with first|last
  · have rev := List.mem_reverse.mpr first
    rw [done.wings.before] at rev
    exact (List.mem_filter.mp rev).1
  rw [done.wings.after_] at last
  exact (List.mem_filter.mp last).1

theorem CutPost.protect (done : CutPost old post after)
    {i : ℕ} {f : Fin 9} {v : Word} (past : i∈h.keys) (field : f≠0)
    (apart : f=1 ∨ f=6 → ∀q∈UpperChain (discretize initial_ H),i≠old.idx.loc q)
    (rd : read splice.heap i f=some v) : read after.heap i f=some v := by
  have live := Retained.read_live rd
  have previous : read done.prepared.saved.heap i f=some v := done.prepared.heap ▸ rd
  have exists_ := Retained.read_live previous
  have same : read done.prepared.marked.heap i f=some v := by
    by_cases seven : f=7
    · subst f;exact (done.prepared.entry.oldSeven i past exists_).trans previous
    exact (done.prepared.entry.foreign i exists_ f seven (.inl field)).trans previous
  have unchanged := done.prepared.frame.read (.inl (done.new_rooms live)) same
  refine (done.frame i (Retained.read_live unchanged) f ?_ ?_).trans unchanged
  · intro eq hit
    obtain ⟨q,mem,e⟩ := List.mem_map.mp (List.mem_of_mem_head? hit)
    exact apart (.inl eq) q (done.wings_old q (List.mem_append_right _ mem)) e.symm
  intro eq hit
  obtain ⟨q,mem,e⟩ := List.mem_map.mp (List.mem_of_mem_head? hit)
  exact apart (.inr eq) q (done.wings_old q (List.mem_append_left _ mem)) e.symm

theorem CutPost.private_read (done : CutPost old post after) {i : ℕ} {f : Fin 9} {v : Word}
    (away : i∉occupied_) (field : f≠0)
    (apart : f=1 ∨ f=6 → ∀q∈UpperChain (discretize initial_ H),i≠old.idx.loc q)
    (rd : read h i f=some v) : read after.heap i f=some v :=
  done.protect (Retained.read_live rd) field apart (post.privateRows i away f _ rd)

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
