module

public import DCH.Merger.Machine.ScanPivotNativeHostLocate
import Mathlib.Tactic

/-! The saved compact predecessor and successor are precisely the two input registers for attachment. Even an empty prefix is resolved by the constant size frame. -/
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

theorem prev_next (stage : Staged w J dir l r A B loc seen)
    (shape : cells d A B=pre++xs++post)
    (prior : w.regs 7=ptr (lastAddr pre))
    (after : w.regs 8=ptr (headAddr post)) :
    w.regs 7=Publish.encode shell_ (pre.map Cell.point).getLast? ∧
      w.regs 8=nextAt ((post.map Cell.point).map shell_) .nil := by
  constructor
  · rw [prior,List.getLast?_map]
    cases e : pre.getLast? with
    | none => simp [lastAddr,e,ptr,Publish.encode]
    | some a =>
      have hm : a∈cells d A B :=
        shape ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? e))
      simp [lastAddr,e,ptr,Publish.encode,located stage hm]
  rw [after,nextAt,List.head?_map,List.head?_map]
  cases e : post.head? with
  | none => simp [headAddr,e,ptr]
  | some a =>
    have hm : a∈cells d A B := shape ▸ List.mem_append_right _ (List.mem_of_mem_head? e)
    simp [headAddr,e,ptr,located stage hm]

theorem begin_ (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (lay : Detail heap_ ρ w.heap)
    (bounds : Bounds w.heap dir (link_ before_) (link_ after_))
    (stage : Staged w I dir l r A B loc seen) (prior : w.regs 7=Publish.encode shell_ left.getLast?)
    (back : Back w.heap link_ loc left) (cut : I.side d=left++arc++right) :
    ∃j,Before ⟨w.regs,w.heap⟩ d (low shell_ left (headers l r d)) j ∧
      FingerTree.Code.read w.heap j (SharedHandle.side d)=some (.ptr (low peer_ left (peer_ rim_))) := by
  unfold low
  cases e : left.getLast? with
  | none =>
    obtain ⟨u,v,eq⟩ := padded c d I
    have mem : rim_∈(src_).side d := eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨link_ rim_,.border ?_ stage.roots.current (stage.directory.header d) bounds.1 ?_,
      (lookup state fits dis lay mem).1⟩
    · rw [e] at prior;exact prior
    · cases d
      · exact rfl
      · exact sentinel state fits stage.legal lay
  | some q =>
    have m := List.mem_of_mem_getLast? e
    have hit : q∈I.side d := cut ▸ List.mem_append_left _ (List.mem_append_left _ m)
    have home := ((compact stage d).2.2 q hit).1
    rw [e] at prior
    exact ⟨link_ q,.inner prior home (back _ m),
      (lookup state fits dis lay (Bordered.padded _ hit)).1⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
