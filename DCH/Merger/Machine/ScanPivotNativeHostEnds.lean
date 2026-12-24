module

public import DCH.Merger.Machine.ScanPivotNativeHostFill
import Mathlib.Tactic

/-! Four fixed source-thread steps suffice to find each coded sentinel. The machine reads neither a length nor a label index. -/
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

def Four (h : Storage) (i : ℕ) (u : Fin 9) (x : ℕ) :=
  ∃a b c,FingerTree.Code.read h i u=some (.ptr a) ∧
    FingerTree.Code.read h a u=some (.ptr b) ∧
    FingerTree.Code.read h b u=some (.ptr c) ∧
    FingerTree.Code.read h c u=some (.ptr x)

theorem four {u : Fin 9} {a b c x : ℕ} {ys : List ℕ}
    (rows : SourceSplice.Links h u (i::a::b::c::x::ys) .nil)
    (copy : ∀i j,FingerTree.Code.read h i u=some (.ptr j) →
      FingerTree.Code.read k (ρ i) u=some (.ptr (ρ j))) :
    Four k (ρ i) u (ρ x) :=
  ⟨_,_,_,copy _ _ rows.1,copy _ _ rows.2.1,copy _ _ rows.2.2.1,copy _ _ rows.2.2.2.1⟩

structure Ends (h : Storage) (i j stop : ℕ) : Prop where
  left : ∃q,Four h i 1 q ∧ FingerTree.Code.read h q 2=some (.ptr j)
  right : ∃q,Four h i 8 q ∧ FingerTree.Code.read h q 2=some (.ptr stop)

theorem guards (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (lay : Detail heap_ ρ h)
    (back : ∀i j,FingerTree.Code.read heap_ i 8=some (.ptr j) →
      FingerTree.Code.read h (ρ i) 8=some (.ptr (ρ j))) :
    Ends h (ρ v₀.core.raw.store.source.l) (link_ before_) (link_ after_) := by
  let key := sheet (c:=c) v₀ false
  have src : ((pad_).side false).map key=v₀.core.raw.store.source.A.map Cell.addr := by
    obtain ⟨_,_,st,_⟩ := state
    obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
    have points : v₀.core.raw.store.source.A.map Cell.point=(pad_).side false := ready.left
    rw [←points,List.map_map]
    apply List.map_congr_left
    intro x hx
    obtain ⟨e,he,oc,_,id⟩ := ready.members (d:=false) hx
    obtain ⟨_,hand⟩ := (ready.refs _ he).1
    have edge := hand.shell false
    rw [oc] at edge
    change v₀.core.raw.store.loc x.point=e.addr at id
    have field : FingerTree.Code.read heap_ (v₀.core.raw.store.loc x.point) (SharedHandle.side false)=
        some (.ptr x.addr) := id ▸ edge
    simp [key,sheet,shell,byField,field]
  have left : before_∈(src_).side false := by
    simp [Rim.Frame.pad,Inputs.side,Rim.Frame.left,Rim.Ends.wrap]
  have right : after_∈(src_).side false := by
    simp [Rim.Frame.pad,Inputs.side,Rim.Frame.left,Rim.Ends.wrap]
  refine ⟨⟨_,?_,(lookup state fits dis lay left).2.1⟩,
    ⟨_,?_,(lookup state fits dis lay right).2.1⟩⟩ <;>
    obtain ⟨_,_,st,_⟩ := state <;>
    obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready <;>
    have path : Thread heap_ v₀.core.raw.store.source.l v₀.core.raw.store.source.A := ready.roots.leftSource
  · have rows := path.forward
    rw [←src,congrArg (fun t => (c.inner.pad t).side false) st.ready.1] at rows
    simp only [Rim.Frame.pad,Inputs.side,Rim.Frame.left,Rim.Ends.wrap,↓reduceIte,
      Bool.false_eq_true,List.cons_append,List.map_cons] at rows
    exact four rows (fun _ _ x => lay.more _ _ _ (.inl rfl) x)
  have rows := path.backward
  rw [←src,congrArg (fun t => (c.inner.pad t).side false) st.ready.1] at rows
  simp only [Rim.Frame.pad,Inputs.side,Rim.Frame.left,Rim.Ends.wrap,↓reduceIte,
    Bool.false_eq_true,List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_nil,Tie.Coding.paint,
    List.reverse_cons,List.cons_append,List.nil_append,List.append_assoc] at rows
  exact four rows back

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
