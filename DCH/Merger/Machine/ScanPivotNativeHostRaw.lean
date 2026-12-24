module

public import DCH.Merger.Machine.ScanPivotNativeHostIdle
import Mathlib.Tactic

/-! For exclusive inputs the finite manager reduces to one raw certificate strike. The physical pivot is its actual argument, and the same raw time and peak are included in the public accounting. -/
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

theorem entry (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (ok : I.Legal) (legal : LegalReplace I d p L) (fit : (target_).points⊆c.domain) :
    (Labelled.entry v₀ (name p) L).ret=some (p,ref_ p,decide (p∈L)) := by
  obtain ⟨idx,book,st,issued,same⟩ := state
  have step := c.bracket.edit fits fit legal
  have found := Labelled.entry_value (Specialized.allowed fits ok) step (C:=c.code) (H:=∅)
    (loc:=book) (v:=v₀) issued
  rw [st.ready.2.2] at found
  rw [same _ legal.exposed];exact found

theorem direct (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (legal : LegalReplace I d p L) (gone : p∉L) (run : raw_ raw) :
    ∃out,(Specialized.ops c).replace v₀ d (name p) L out ∧ out.state.core.raw=raw.state ∧
      raw.time≤out.time ∧ raw.peak≤out.peak := by
  have found := entry state fits ok legal fit
  rw [decide_eq_false gone] at found
  obtain ⟨_,_,st,_⟩ := state
  have lead := Bordered.owner (unique fits dis)
    (Tie.leader_mem ∅ (Tie.side_in (Bordered.padded c.outer legal.present))) (Bordered.padded c.outer legal.present)
  have owner := (Labelled.owner_read c.cover (Specialized.allowed fits ok) st
    (Specialized.inside fits legal.exposed)).1.trans lead
  rw [st.ready.2.2] at owner
  let gate := Labelled.immediate v₀.core (ref_ p)
  let res := Labelled.finish v₀.core d (Labelled.row d L) (L.map (c.code.cell ∅ d)) raw
  let out := Labelled.spliceResult c.code gate d L res
  have patch : Labelled.Patch c.code v₀.core d (ref_ p) L out := by
    refine ⟨gate,res,.same owner,?_,rfl⟩
    rw [(Labelled.load_spec ..).1]
    exact ⟨raw,run,rfl⟩
  refine ⟨_,Labelled.Replace.edit found patch,rfl,?_,?_⟩
  · simp only [out,Labelled.publish,Labelled.spliceResult,res,Labelled.finish];omega
  simp only [out,Labelled.publish,Labelled.spliceResult,res,Labelled.finish];omega

theorem total (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (legal : LegalReplace I d p L) (gone : p∉L) :
    ∃raw,raw_ raw := by
  obtain ⟨_,_,st,_⟩ := state
  have step := c.bracket.edit fits fit legal
  have fresh := Specialized.allowed fit legal.result
  rw [←c.bracket.commute fits legal.present L] at fresh
  have form := Labelled.patch_form c.code (Specialized.allowed fits ok) (Tie.Flags.empty _) step fresh gone
  have lead := Bordered.owner (unique fits dis)
    (Tie.leader_mem ∅ (Tie.side_in step.present)) step.present
  have prep : Tie.prepare src_ ∅ d p=∅ := by rw [Tie.prepare,ite_eq_left lead]
  rw [prep] at form
  have after := form.now.domain c.code (Tie.retire ∅ d p)
  rw [←form.effect] at after
  obtain ⟨ans,run⟩ := Bordered.replace_total c.cover st.ready (form.old.domain c.code ∅) form.legal after
  rw [←Labelled.mapped,st.ready.2.2] at run
  exact ⟨ans,run⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
