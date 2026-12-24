module

public import DCH.Merger.Machine.ScanPivotNativeHostBand
import Mathlib.Tactic

/-! Physical source and sentinel references are recovered from the frame and the finite merger state, with no new search structure. -/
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

theorem lookup (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (lay : Detail heap_ ρ h) (m : q∈(src_).side d) :
    FingerTree.Code.read h (link_ q) (SharedHandle.side d)=some (.ptr (peer_ q)) ∧
      FingerTree.Code.read h (peer_ q) 2=some (.ptr (link_ q)) ∧
      FingerTree.Code.read h (peer_ q) 0=some (.ptr (base_ q)) ∧
      FingerTree.Code.read h (base_ q) 0=some (.scalar (c.code.cell ∅ d q).1) := by
  have id := top fits dis m
  have present : c.code.cell ∅ d q∈(pad_).side d := by
    obtain ⟨_,_,st,_⟩ := state
    apply Bordered.padded
    rw [st.ready.1,c.code.side]
    exact List.mem_map_of_mem m
  obtain ⟨side_,two,zero,base⟩ := sheet_row state present
  have same : ref_ q=v₀.core.raw.store.loc (c.code.cell ∅ d q) := congrArg _ id
  simp only [Function.comp_apply,same]
  exact ⟨lay.more _ _ _ (by cases d <;> simp [SharedHandle.side]) side_,
    lay.shell _ _ _ zero two,lay.ptr _ _ _ (.inl rfl) zero,lay.scalar _ _ base⟩

theorem sentinel (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (ok : I.Legal)
    (lay : Detail heap_ ρ h) : FingerTree.Code.read h (link_ before_) 1=
      some (.ptr (link_ c.outer.gate.left)) := by
  have path := code_chain state fits ok
  obtain ⟨_,_,st,_⟩ := state
  have valid : v₀.core.raw.store.model.Valid := st.ready.2.1
  let handles := (pad_).visible.map v₀.core.raw.store.loc
  have rows : Doubly heap_ handles := valid.bridge.shown
  obtain ⟨pre,post,e⟩ : ∃pre post,handles=pre++[ref_ c.outer.gate.left]++ref_ before_::post := by
    dsimp only [handles]
    rw [path]
    simp only [Rim.Frame.visible,Rim.Ends.wrap,List.cons_append,List.map_cons,
      List.map_nil,List.map_append,List.map_map,List.append_assoc]
    exact ⟨[_,_,_,_],_,rfl⟩
  rw [e] at rows
  have prev := rows.guards.1
  rw [List.getLast?_concat] at prev
  exact lay.more _ _ _ (.inl rfl) prev

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
