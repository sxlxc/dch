module

public import DCH.Merger.Machine.ScanPivotNativePortFeed
public import DCH.Merger.Machine.ScanPivotDynamicHistory
import Mathlib.Tactic

/-! For disjoint inputs every live base keeps its original priority. The public names and the internal coded handles are linked through the actual issued slots. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
local notation "src_" => (c.outer.pad I)
local notation "dst_" => (c.outer.pad (I.replace d p L))
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "code'_" => (c.code.paint ∅ (c.outer.pad (I.replace d p L)))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

def Tagged (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (I : Inputs)
    (name : Point → ℕ) : Prop :=
  ∃ idx book,Labelled.Stored c.code v₀.core (c.outer.pad I) ∅ book ∧
    v₀.book.Issued (Tie.Book.scope (c.outer.pad I)) idx
      (book.locate ∘ c.code.top (c.outer.pad I) ∅) ∧ ∀q∈I.visible,name q=idx q

theorem Tagged.rep (s : Tagged c v₀ I name) : Specialized.rep c v₀ I name := by
  obtain ⟨idx,book,st,issued,eq⟩ := s
  exact ⟨idx,⟨∅,book,Tie.Flags.empty _,st,issued⟩,eq⟩

theorem unique (fits : I.points⊆c.domain) (dis : exclusive I) :
    exclusive src_ := by
  change Disjoint (c.outer.pad I).left.toFinset (c.outer.pad I).right.toFinset
  rw [(c.outer.sides I).1,(c.outer.sides I).2]
  exact c.bracket.disjoint (Finset.subset_union_left.trans fits) (Finset.subset_union_right.trans fits) dis

theorem first (fits : I.points⊆c.domain) (ok : I.Legal)
    (run : (Specialized.ops c).create I.left I.right out) :
    Tagged c out.state I (Tie.Book.first I) := by
  obtain ⟨raw,exec,rfl⟩ := run
  rw [(Extended.Adapter.entry _ _).1] at exec
  obtain ⟨out,run,rfl⟩ := exec
  obtain ⟨loc,good⟩ := run.correct c.cover (Specialized.allowed fits ok)
  have public_ := Tie.Book.emit_spec (Tie.Book.initial (fun _ => 0) (loc.locate ∘ c.code.top src_ ∅))
    (fun _ _ e => e) (Tie.Book.nodup src_) (good.stored.value c.cover (Specialized.allowed fits ok))
  simp only [←good.shown,Set.empty_union] at public_
  exact ⟨Tie.Book.extend 0 (fun _ => 0) (src_).visible,loc,good.stored,public_.1,
    fun _ m => (Tie.Book.framed c.bracket fits m).symm⟩

def source (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (d : Bool) (q : Point) :=
  v₀.core.raw.base d (c.code.cell ∅ d q)

def fetch (v₀ : Labelled.Manager c.inner) (id : ℕ) := match v₀.book.slot id with
  | some (_,ref) => match v₀.core.raw.link ref with
    | some (.ptr x) => x
    | _ => 0
  | none => 0

theorem Tagged.fetch (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (ok : I.Legal)
    (dis : exclusive I) (vis : q∈I.visible) (own : q∈I.side d) :
    Port.fetch v₀ (name q)=source c v₀ d q := by
  obtain ⟨idx,book,st,issued,same⟩ := state
  have field := issued.get q (Tie.Book.mem_scope.mpr (Specialized.inside fits vis))
  have seen : q∈(src_).side d := Bordered.padded _ own
  have leader := Bordered.owner (unique fits dis)
    (Tie.leader_mem ∅ (Tie.side_in seen)) seen
  have marked := Labelled.marked (Tie.on_marks src_ ∅ d (Tie.on_mem ∅ seen)) c.code
  rw [Tie.mark_side] at marked
  have link := Bordered.link st.ready (((Specialized.allowed fits ok).domain c.code ∅).geometry c.cover).2 marked
  simp only [Port.fetch,same _ vis,field,Function.comp_apply,Tie.Coding.top,Tie.key,leader,link]
  rfl
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
