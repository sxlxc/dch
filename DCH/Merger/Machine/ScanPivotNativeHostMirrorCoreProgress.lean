module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDispatch
import Mathlib.Tactic

/-! One side-parametric routine handles every legal packet through the first repair boundary, including an unchanged merger. -/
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

namespace Shortcuts

/-- At the first phase boundary the remaining budget includes the
certificate bill and the potential for the revised archive. In the
identity branch all the beginning credit is still available. -/
def Progress (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (φ : Names)
    (D : Physical.Directory) (dir l r : ℕ) (A B : List Cell) (es : List Item)
    (I : Inputs) (start name : Point→ℕ) (d : Bool) (p : Point) (L : List Point)
    (s : Local) (α : Fin 185→Word) (w : Wide) (leftover : ℕ) : Prop :=
  (p∈L ∧ ∃t : Local,w=t.extend α ∧ Compact.Result D s t dir l r A B es I d p L start start ∧
      t.heap=s.heap ∧ t.reg 0=.nil ∧ I.replace d p L=I ∧ I.report (I.replace d p L)=[] ∧
      Equipped c v₀ φ D dir l r A B (I.replace d p L) start name t.heap ∧
      leftover=deposit (I.left.length+I.right.length)) ∨
  (p∉L ∧ ∃m : Local,∃deck : Deck v₀.core.raw.store φ m.heap d,∃idx : Directory deck,
    ∃u target searched after,∃(land : Landing deck (c.code.top (c.outer.pad I) ∅ p)
      (L.map (c.code.cell ∅ d)) after) (used : Selected idx land searched) (cert : Certified used),
      m.heap=s.heap ∧ Sourced idx ∧ w=target.extend (saved u α) ∧
      At s u start p (φ (address c v₀ I p)) dir L ∧
      (∃st : Tested cert target,st.classified) ∧ leftover=cert.bill+9*cert.potential)

def prefixCode (δ : Tie.Dust) (d : Bool) := dispatch (classify δ d)

theorem prefix_runs (eq : c.code.send=Tie.image δ)
    (e : Equipped c v₀ φ D dir l r A B I start name s.heap) (fit : (target_).points⊆c.domain)
    (legal : LegalReplace I d p L) (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (α : Fin 185 → Word) :
    ∃w work left,(prefixCode δ d).Runs (s.extend α) w work (s.size+14*L.length+44) ∧
      Progress c v₀ φ D dir l r A B es I start name d p L s α w left ∧
      work+left≤deposit (I.left.length+I.right.length)+(charge+18)*(1+L.length) := by
  by_cases keep : p∈L
  · obtain ⟨t,run,result,heap,out,same,empty,ready⟩ :=
      retain_runs (es:=es) e legal keep arg packet (classify δ d) α
    refine ⟨_,18,_,run.mono le_rfl (by omega),.inl
      ⟨keep,t,rfl,result,heap,out,same,empty,ready,rfl⟩,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨m,deck,idx,u,t,searched,after,land,used,cert,heap,src,run,at_,st,fund,bill⟩ :=
    moving_runs eq e fit legal keep arg root packet α
  refine ⟨_,_,_,run,.inr ⟨keep,m,deck,idx,u,t,searched,after,land,used,cert,heap,src,rfl,at_,st,rfl⟩,?_⟩
  rw [←Nat.add_assoc]
  exact bill.trans (Nat.add_le_add_right fund _)

end Shortcuts

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
