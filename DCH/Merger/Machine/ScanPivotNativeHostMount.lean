module

public import DCH.Merger.Machine.ScanPivotNativeHostEnvironment
import Mathlib.Tactic

/-! At the internal return boundary only old associations outside the removed input must be retained. The finite replacement theorem supplies every locator identity, including hidden ones. -/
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

structure Mount (c : Specialized.Setting) (v₀ v₁ : Labelled.Manager c.inner) (ρ : ℕ → ℕ)
    (s : Storage) (I : Inputs) (p : Point) (dir l r : ℕ) (A B : List Cell)
    (es : List Item) (loc : Point → ℕ) : Prop where
  rows : Separate v₁.core.raw.store.source.heap ρ s dir l r A B es
  bounds : Bounds s dir (ρ (address c v₀ I c.outer.inner.left)) (ρ (address c v₀ I c.outer.inner.right))
  front : ∀d,∀q∈I.side d,q≠p → FingerTree.Code.read s (ρ (source c v₀ d q)) 2=some (.ptr (loc q))
  back : Reverse s (ρ ∘ address c v₀ I) loc I

theorem old_side (mem : q∈(target_).side g) (new_ : q∉L) : q∈I.side g := by
  by_cases same : g=d
  · subst g;rw [Solo.side_after] at mem
    exact (splice_mem_source _ _ _ mem).resolve_right new_
  obtain rfl : g=(!d) := by cases g <;> cases d <;> first | rfl | contradiction
  rwa [Solo.other_after] at mem

theorem unchanged (fits : I.points⊆c.domain) (ok : I.Legal)
    (edit : LegalReplace I d p L) (gone : p∉L) (mem : q∈(target_).side g) (new_ : q∉L)
    (shift : Shift c v₀ out.state I d p L) :
    source c out.state g q=source c v₀ g q := by
  have was := old_side mem new_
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

theorem mounted (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (dis : exclusive I) (now : exclusive target_)
    (edit : LegalReplace I d p L) (gone : p∉L) (missing : p∉(target_).points)
    (run : (Specialized.ops c).replace v₀ d (name p) L out)
    (ready : SharedHandle.Creation.Ready a I dir l r A B es)
    (align_ : ∀q∈(A++B).map Cell.point,locate es q=start q)
    (initial : Mount c v₀ out.state ρ a.heap I p dir l r A B es start)
    (guards : Bounds w.heap dir (link_ before_) (link_ after_))
    (up : Updated D d a w I dir l r A B es p L pre old post xs loc) :
    Tagged c out.state target_ freshName_ ∧
      Partial c out.state ρ w.heap target_ dir l r first_ second_ loc L := by
  obtain ⟨tags,shift⟩ := state.update fits fit ready.legal dis edit gone run
  have same := stable state fits fit ready.legal dis now edit gone run
  have saved := carry state fits fit ready.legal dis edit gone run
  obtain ⟨left,ne,right,diff⟩ := rim fits edit.exposed
  obtain ⟨lay,apart⟩ := initial.rows.splice ready up
  refine ⟨tags,lay,apart,?_,?_,?_⟩
  · rw [saved _ left ne,saved _ right diff]
    exact guards
  · intro g q m away
    have was := old_side m away
    have has := points_of_ready ready (Tie.side_in was)
    have id := unchanged (out:=out) fits ready.legal edit gone m away shift
    obtain ⟨live,off⟩ := initial.rows.live _ (source_key tags fit m)
    rw [FingerTree.Code.read,up.frame _ live off,up.stable _ has,align_ _ has,id]
    exact initial.front _ _ was (by rintro rfl;exact missing (Tie.side_in m))
  intro q m away
  obtain ⟨g,hg⟩ : ∃g,q∈(target_).side g := by
    rcases Finset.mem_union.mp m with h|h
    · exact ⟨false,List.mem_toFinset.mp h⟩
    exact ⟨true,List.mem_toFinset.mp h⟩
  have was := old_side hg away
  have has := points_of_ready ready (Tie.side_in was)
  rw [up.stored _ m (by rintro rfl;exact missing m) _ (by decide),ite_eq_right away,
    align_ _ has,same g q was hg]
  exact initial.back _ (Tie.side_in was)

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
