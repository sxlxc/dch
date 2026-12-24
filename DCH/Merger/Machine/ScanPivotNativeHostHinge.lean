module

public import DCH.Merger.Machine.ScanPivotNativeHostImage
import Mathlib.Tactic

/-! The physical inner frame and the raw receipt imply the complete handoff to the caller's splice, even when a predecessor was hidden before the edit. -/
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

theorem scalar_base (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (hit : q∈I.side g) :
    FingerTree.Code.read heap_ (source c v₀ g q) 0=some (.scalar (c.code.cell ∅ g q).1) := by
  have present : c.code.cell ∅ g q∈(pad_).side g := by
    obtain ⟨_,_,st,_⟩ := state
    rw [st.ready.1]
    exact Bordered.padded _ (row fits hit)
  exact (sheet_row state present).2.2.2

theorem remains (fits : I.points⊆c.domain) (legal : LegalReplace I d p L)
    (shift : Shift c v₀ out.state I d p L) (mem : q∈I.side g) (ne : q≠p) :
    q∈(target_).side g ∧ source c out.state g q=source c v₀ g q := by
  constructor
  · by_cases same : g=d
    · subst g;rw [Solo.side_after];exact mem_splice_of_ne mem ne
    obtain rfl : g=(!d) := by cases g <;> cases d <;> first | rfl | contradiction
    rw [Solo.other_after];exact mem
  apply shift.1 _ _ (row fits mem)
  by_cases same : g=d
  · subst g
    right
    intro e
    have h := Tie.confined c.outer fits
    have bad := c.code.injective
      (show Tie.mark ∅ d q∈Tie.pool _ from Tie.mem_pool.mpr (h (Tie.side_in (Bordered.padded _ mem))))
      (show Tie.key src_ ∅ p∈Tie.pool _ from Tie.mem_pool.mpr
        (h (Tie.side_in (Bordered.padded _ legal.present)))) e
    exact ne (congrArg Tie.Mark.pt bad)
  exact .inl same

theorem open_core (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (dis : exclusive I)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out)
    (initial : Housing c v₀ ρ D dir l r A B I start s.heap)
    (result : CoreReturn c v₀ out.state.core.raw ρ D s t dir l r A B I start p L) :
    ∃es reg,SharedHandle.Creation.Ready ⟨reg,t.heap⟩ I dir l r A B es ∧
      (∀q∈(A++B).map Cell.point,locate es q=start q) ∧
      Stored D dir l r A B I start t.heap ∧ Mount c v₀ out.state ρ t.heap I p dir l r A B es start := by
  have host := result.outer.frame.stored initial.1
  obtain ⟨reg,es,ready,align_⟩ := host.1.expose
  obtain ⟨tags,shift⟩ := state.update fits fit ready.legal dis legal gone run
  have cache := initial.2.1
  refine ⟨es,reg,ready,align_,host,result.numeric.separate ready align_,
    ⟨(result.outer.header _ (.inl rfl)).trans cache.bounds.1,
      (result.outer.header _ (.inr rfl)).trans cache.bounds.2⟩,?_,
      fun _ m => (result.outer.handle _ m).trans (cache.back _ m)⟩
  intro g q hq ne
  obtain ⟨member,id⟩ := remains (out:=out) fits legal shift hq ne
  apply (result.scalar _ _ (scalar_base state fits hq) ?_).trans (cache.front _ _ hq)
  rw [←id]
  exact source_key tags fit member

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
