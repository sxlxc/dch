module

public import DCH.Merger.Machine.ScanPivotNativeHostEdit
import Mathlib.Tactic

/-! The repeated pivot branch uses the caller's two actual base pointers, returns an empty chain and keeps both projection directions in place. -/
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

theorem preserves {s t u : Local} (eq : s.heap=u.heap)
    (step_ : Result c v₀ ρ D s t dir l r A B es I J d L start loc) :
    Result c v₀ ρ D u t dir l r A B es I J d L start loc := by
  have size : u.size=s.size := by rw [PointerMachine.Store.size,PointerMachine.Store.size,eq]
  exact ⟨size ▸ step_.size,step_.stable,step_.valid,step_.output,by rw [←eq];exact step_.resident,
    by rw [←eq];exact step_.frame,by simp only [OutputOwned,←eq];exact step_.fresh⟩

theorem idle (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (legal : LegalReplace I d p L) (keep : p∈L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out)
    (initial : Housing c v₀ ρ D dir l r A B I start s.heap) :
    Tagged c out.state target_ freshName_ ∧
      Result c out.state ρ D s (s.put 0 .nil) dir l r A B es I target_ d L start start := by
  have ok := initial.1.1.index.choose_spec.legal
  have eq : target_=I := by rw [Solo.retain_one ok legal keep,Retained.unchanged]
  have same : out.state=v₀ := by
    obtain ⟨idx,book,st,issued,same⟩ := state
    have old := Specialized.allowed fits ok
    have edit := c.bracket.edit fits (show (target_).points⊆c.domain by rw [eq];exact fits) legal
    have found := Labelled.entry_value old edit (C:=c.code) (H:=∅) (loc:=book) (v:=v₀) issued
    change Labelled.Replace _ _ _ _ _ _ at run
    rw [same _ legal.exposed] at run
    cases run with
    | same => rfl
    | edit lookup =>
      rw [found,decide_eq_true keep] at lookup
      cases lookup
  have report : fresh_=[] := by rw [eq];exact Retained.no_report I
  have core := Init.unchanged (s:=s) (es:=es) initial.1 legal keep
  rw [same]
  refine ⟨?_,core.size,core.stable,core.valid,core.output,⟨A,B,?_,?_,?_⟩,fun _ _ _ _ => rfl,?_⟩
  · rw [eq,Retained.no_report,Tie.Book.extend];exact state
  · rw [eq];exact initial
  · rw [report,eq]
    exact ⟨s.heap,[],initial,Extends.refl _,rfl,trivial,rfl,by simp,by simp⟩
  · rw [eq]
    exact ⟨fun _ h _ => h,fun q h _ => ⟨q,h,rfl⟩⟩
  intro xs hd
  cases xs with
  | nil => simp
  | cons c cs => exact False.elim (Word.noConfusion (show Word.nil=.ptr c.addr from hd))

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
