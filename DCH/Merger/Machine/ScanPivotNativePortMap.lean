module

public import DCH.Merger.Machine.ScanPivotNativePortPaper
import Mathlib.Tactic

/-! Maintain one forward field at every live manager base. Only records in the input packet need to be written, including any that remain hidden. -/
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

def Map (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (I : Inputs)
    (loc : Point → ℕ) (links : Pointers) :=
  ∀d,∀q∈I.side d,links (source c v₀ d q)=loc q

theorem row (_fits : I.points⊆c.domain) (m : q∈I.side d) :
    c.code.cell ∅ d q∈(code_).side d := by
  rw [c.code.side]
  exact List.mem_map_of_mem (Bordered.padded _ m)

theorem Tagged.equal (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (m : q∈I.side d) (n : x∈I.side g) (same : source c v₀ d q=source c v₀ g x) : q=x := by
  obtain ⟨_,_,st,_⟩ := state
  have eq := Bordered.base_injective st.ready (row fits m) (row fits n) same
  have subset := Tie.confined c.outer fits
  exact congrArg Tie.Mark.pt (c.code.injective
    (show Tie.mark ∅ d q∈Tie.pool _ from Tie.mem_pool.mpr (subset (Tie.side_in (Bordered.padded _ m))))
    (show Tie.mark ∅ g x∈Tie.pool _ from Tie.mem_pool.mpr (subset (Tie.side_in (Bordered.padded _ n)))) eq)

variable {links : Pointers}

def patch (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (w : Memory)
    (links : Pointers) (d : Bool) (L : List Point) : TimeM ℕ Pointers := do
  let old ← paperPacket c v₀ d L
  let new_ ← host w.heap (w.regs 9) (w.regs 7) d L
  bind links old new_

theorem patch_spec (state : Tagged c out.state target_ freshName_) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive target_)
    (edit : LegalReplace I d p L) (gone : p∉L) (shift : Shift c v₀ out.state I d p L)
    (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (stable : ∀q∈I.points,loc q=start q) (prior : Map c v₀ I start links) :
    Map c out.state target_ loc (patch c v₀ w links d L).ret ∧
    (patch c v₀ w links d L).time≤71*L.length+19 := by
  have packet := packet_spec (out:=out) shift
  have ids := inserted up
  obtain ⟨cost,hit,off⟩ := bind_spec links (source c out.state d) loc L
  simp only [patch,TimeM.ret_bind,TimeM.time_bind,packet.1,ids.1,cost,ids.2]
  refine ⟨?_,by omega⟩
  intro g q mem
  by_cases new_ : q∈L
  · obtain rfl := Bordered.owner dis mem (Tie.inserted ok edit gone new_)
    exact hit q new_ (fun _ m => state.equal fit mem (Tie.inserted ok edit gone m))
  have was : q∈I.side g := by
    by_cases same : g=d
    · subst g;rw [Solo.side_after] at mem
      exact (splice_mem_source _ _ _ mem).resolve_right new_
    obtain rfl : g=(!d) := by cases g <;> cases d <;> first | rfl | contradiction
    rwa [Solo.other_after] at mem
  have id : source c out.state g q=source c v₀ g q := by
    apply shift.1 _ _ (row fits was)
    by_cases same : g=d
    · subst g
      right
      intro e
      have h := Tie.confined c.outer fits
      have bad := c.code.injective
        (show Tie.mark ∅ d q∈Tie.pool _ from Tie.mem_pool.mpr (h (Tie.side_in (Bordered.padded _ was))))
        (show Tie.key src_ ∅ p∈Tie.pool _ from Tie.mem_pool.mpr
          (h (Tie.side_in (Bordered.padded _ edit.present)))) e
      exact Tie.erased ok edit gone ((show q=p from congrArg Tie.Mark.pt bad) ▸ mem)
    exact .inl same
  rw [off, id,prior _ _ was,stable _ (Tie.side_in was)]
  intro m
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp m
  exact new_ (state.equal fit (Tie.inserted ok edit gone hx) mem eq ▸ hx)
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
