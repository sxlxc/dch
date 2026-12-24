module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorRegistry
import Mathlib.Tactic

/-! Run the paper's source entry directly on an interleaved manager and caller. The actual Remove, splice, purge and allocations yield the checked bridge scene. The old source image is interpreted only by the proof. -/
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

def Resident (W : SourceImage I) (φ : Names) (h : Storage) :=
  View W.heap φ h ∧ parents h φ W.root W.l W.r

structure Opened (W : SourceImage I) (φ : Names) (h : Storage) (d : Bool)
    (p : Point) (L : List Point) (v : Mem) where
  initial : Mem
  xs : List Cell
  splice : Mem
  room : Point → Bool → ℕ
  old : Atlas I (relocated φ W)
  portal : Portal W φ h old
  packet : PacketView (inside h (φ W.root)) initial I (φ W.root) (φ W.l) (φ W.r)
    (W.A.map (cell φ)) (W.B.map (cell φ)) (book φ W) p L xs (xs.map (fun x => (x.point,x.base)))
  bases : ∀x∈xs,x.base∉h.keys
  post : SplicePost h splice I d p L (φ W.root) (φ W.l) (φ W.r)
    (W.A.map (cell φ)) (W.B.map (cell φ)) (book φ W) xs (incidences φ W.slots)
  scene : BridgeEntry post (roomsAt φ W) v room
  marks : CutMarks h v.heap (W.A.map (cell φ)) (W.B.map (cell φ)) p (old.data p) (roomsAt φ W) room
  size : v.size≤h.keys.card+5*L.length+4

theorem perform (rep : W.links) (eqs : W.cache) (old : Resident W φ caller.heap)
    (legal : LegalReplace I d p L) (gone : p∉(target_).points)
    (dis : exclusive I) (now : exclusive target_)
    (data : Dye.Private caller entry L xs)
    (arg : caller.reg 0=.ptr (readAt φ W p)) :
    ∃v,(sourceEntry d).Runs entry v (openTime d L.length) (caller.size+5*L.length+4) ∧
      Nonempty (Opened W φ caller.heap d p L v) := by
  obtain ⟨a,portal⟩ := relocate rep eqs old.1 old.2
  have at_ : caller.reg 0=.ptr (locate handles_ p) := by
    obtain ⟨_,ready⟩ := rep.ready
    rw [book,locate_relocated φ ready (points_of_ready ready (Tie.visible_point legal.exposed))]
    exact arg
  have input := data.fields portal.ready rfl at_
  obtain ⟨t,first,post,limit⟩ :=
    splice_runs input legal gone dis now portal.chain a _ portal.mixed _ portal.lost
  obtain ⟨v,rooms,second,⟨ent⟩,cut⟩ :=
    post.prepare_bridges portal.ready a portal.mixed portal.private_ portal.unique
  have peak := first.output_size
  have stage := data.size
  have full := Routine.seq_runs 5 first second
  exact ⟨v,full.mono le_rfl (by omega),
    ⟨entry,xs,t,rooms,a,portal,input,data.bases,post,ent,cut,
      by change v.size≤caller.size+5*L.length+4;rw [ent.size];omega⟩⟩

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
