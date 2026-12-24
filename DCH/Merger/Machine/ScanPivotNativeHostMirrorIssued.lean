module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCompose
import Mathlib.Tactic

/-! Preconditions for the remaining raw splice and certificate update come solely from the actual Remove execution. Register 29 still addresses the original packet, including when it is empty. -/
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

structure Issued (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (φ : Names) (D : Physical.Directory) (s : Local) (I : Inputs) (start : Point → ℕ)
    (dir : ℕ) (d : Bool) (p : Point) (L : List Point) (entry : Mem) : Prop where
  gone : p∉L
  packet : Packet D entry.heap L (entry.reg 29)
  position : View v₀.core.raw.store.source.heap φ entry.heap
  dispatch : ∃(u : Local) (α : Fin 185 → Word) (mk : Marks v₀.core.raw.store.source φ d
      (c.code.top (c.outer.pad I) ∅ p) (L.map (c.code.cell ∅ d)) []),
    At s u start p (φ (address c v₀ I p)) dir L ∧
    (send d).Runs (u.extend α) (entry.extend (saved u α)) (sendTime d) (u.size+4) ∧
    Held v₀.core.raw.store.source φ d (c.code.top (c.outer.pad I) ∅ p) (L.map (c.code.cell ∅ d))
      [] (posted u α) entry mk

theorem issue (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (v : View heap_ φ s.heap) (at_ : At s m₀ start p bound_ dir L)
    (packet : Packet D s.heap L (s.reg 1)) (α : Fin 185 → Word) :
    ∃entry,(send d).Runs (m₀.extend α) (entry.extend (saved m₀ α)) (sendTime d) (m₀.size+4) ∧
      Issued c v₀ φ D s I start dir d p L entry := by
  obtain ⟨entry,mk,sent,held⟩ := send_runs state fits fit ok dis legal gone
    (by rw [at_.heap];exact v) at_.coded α []
  have ex : Extends s.heap entry.heap := by
    rw [←at_.heap]
    exact fun _ _ lk => held.added.lookup lk
  obtain ⟨xs,head,src,pts,base⟩ := packet.contents
  refine ⟨entry,sent,gone,⟨xs,?_,ex.chain src,pts,base⟩,v.extend ex,m₀,α,mk,at_,sent,held⟩
  exact held.input.trans (at_.input.trans head)

/-- The post-Remove continuation. The finite body gets only the current machine store. -/
def Tail (P₁ : Routine 192 9) (K : ℕ) (c : Specialized.Setting)
    (v₀ : Labelled.Manager c.inner) (φ : Names) (D : Physical.Directory) (s : Local)
    (dir l r : ℕ) (A B : List Cell) (I : Inputs) (start : Point → ℕ) (d : Bool) (p : Point)
    (L : List Point) : Prop :=
  ∀entry,Issued c v₀ φ D s I start dir d p L entry →
    ∃raw t,(Bordered.ops c.inner).replace v₀.core.raw d (address c v₀ I p)
      (L.map (c.code.cell ∅ d)) raw ∧
      P₁.Runs entry t (K*raw.time) (s.size+4+K*raw.peak) ∧
      Published c v₀ raw.state φ D s t dir l r A B I start L

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
