module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreProgress
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreAssembled
import Mathlib.Tactic

/-! Public creation, ordered transfer and both branches of the first Replace prefix on the shared heap. -/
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

namespace Assembly

/-- The heap chosen by creation is shared by the two branches.
Arguments are selected only after the public report has been taken. -/
def Accepts (v : Assembly c D s A B I k) (δ : Tie.Dust) : Prop :=
  ∀(d : Bool) (p : Point) (L : List Point),LegalReplace I d p L →
    (I.replace d p L).points⊆c.domain →
    ∀q : Local, Merger.Physical.Extends k q.heap →
    q.reg 0=.ptr (locate v.items p) → q.reg 9=.ptr v.root → Packet D q.heap L (q.reg 1) →
    ∀α : Fin 185→Word, ∃w time left,
      (Shortcuts.prefixCode δ d).Runs (q.extend α) w time (q.size+14*L.length+44) ∧
      Shortcuts.Progress c v.manager.state v.names D v.root v.left v.right A B v.items I
        (locate v.items) (Tie.Book.first I) d p L q α w left ∧
      time+left≤deposit (I.left.length+I.right.length)+(Shortcuts.charge+18)*(1+L.length) ∧
      v.elapsed+v.manager.state.phi+(time+left)≤
        initRate*(1+I.left.length+I.right.length)+(Shortcuts.charge+18)*(1+L.length)

private theorem joined_bill {a b p n k x : ℕ} (setup : a+(b+p)≤n) (step : x≤p+k) :
    a+b+x≤n+k := by omega

theorem accepts {v : Assembly c D s A B I k} (eq : c.code.send=Tie.image δ)
    (ready : v.ready)
    (paid : v.elapsed+v.initial ≤ initRate*(1+I.left.length+I.right.length)) :
    v.Accepts δ := by
  intro d p L legal fit q ex arg root packet α
  obtain ⟨w,time,left,run,post,bill⟩ :=
    Shortcuts.prefix_runs (es:=v.items) eq (Equipped.extend ready ex) fit legal arg root packet α
  exact ⟨w,time,left,run,post,bill,joined_bill paid bill⟩

end Assembly

theorem create_prefix (eq : c.code.send=Tie.image δ)
    (legal : I.Legal) (fits : I.points⊆c.domain) (dis : exclusive I)
    (lhs : s.reg 0=head A) (rhs : s.reg 1=head B) (a : Chain s.heap 1 A) (b : Chain s.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right)
    (bases : BasesFrom D A B) :
    ∃k,∃v : Assembly c D s A B I k,v.ready ∧
      Transfer D v.output.heap I.visible (v.output.reg 0) (publicTable (locate v.items) v.output.heap)
        (Stored D v.root v.left v.right A B I (locate v.items)) ∧
      v.elapsed+v.initial ≤ initRate*(1+I.left.length+I.right.length) ∧
      k.keys.card≤s.size+95*(I.left.length+I.right.length)+1522 ∧
      s.size+2*(I.left.length+I.right.length)+3+v.manager.peak+(95*(I.left.length+I.right.length)+1522)
        ≤ s.size+initRate*(1+I.left.length+I.right.length) ∧ v.Accepts δ := by
  obtain ⟨k,v,ready,paid,live,peak⟩ := assemble legal fits dis lhs rhs a b nd pa pb bases
  exact ⟨k,v,ready,v.created.transfer,paid,live,peak,Assembly.accepts eq ready paid⟩

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
