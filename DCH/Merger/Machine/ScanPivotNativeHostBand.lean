module

public import DCH.Merger.Machine.ScanPivotNativeHostDetail
import Mathlib.Tactic

/-! The entire coded source thread, including both rim guards, is already present in the finite manager. Only the interval traversed by the zip contributes execution cost. -/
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

def peer (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (d : Bool) :=
  sheet (c:=c) v₀ d ∘ c.code.cell ∅ d

theorem all_rows (state : Tagged c v₀ I name) (d : Bool) :
    let key := sheet (c:=c) v₀ d
    SourceSplice.Links heap_ 1 (((pad_).side d).map key) .nil := by
  obtain ⟨_,_,st,_⟩ := state
  let src := v₀.core.raw.store.model.source
  obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
  have eq : (cells d src.A src.B).map Cell.point=(pad_).side d := by
    cases d <;> first | exact ready.left | exact ready.right
  have path : Thread heap_ (headers src.l src.r d) (cells d src.A src.B) := by
    cases d <;> first | exact ready.roots.leftSource | exact ready.roots.rightSource
  have keys : ((pad_).side d).map (sheet (c:=c) v₀ d)=(cells d src.A src.B).map Cell.addr := by
    rw [←eq,List.map_map]
    apply List.map_congr_left
    intro x hx
    obtain ⟨e,he,oc,_,id⟩ := ready.members (d:=d) hx
    obtain ⟨_,hand⟩ := (ready.refs _ he).1
    have edge := hand.shell d
    rw [oc] at edge
    change v₀.core.raw.store.loc x.point=e.addr at id
    have field : FingerTree.Code.read heap_ (v₀.core.raw.store.loc x.point) (SharedHandle.side d)=
        some (.ptr x.addr) := id ▸ edge
    simp [sheet,shell,byField,field]
  dsimp only
  rw [keys]
  exact path.forward.2

theorem band (state : Tagged c v₀ I name) (d : Bool) (lay : Detail heap_ ρ h) :
    let route := ρ ∘ peer c v₀ d
    SourceSplice.Links h 1 (route (rimSide c d)::(I.side d).map route)
      (.ptr (route (rimStop c d))) := by
  have rows := all_rows state d
  obtain ⟨_,_,st,_⟩ := state
  let key := peer c v₀ d
  obtain ⟨a,b,tail,e⟩ := Labelled.first_rows c.inner v₀.core.raw.inputs d
  obtain ⟨u,v,l⟩ := padded c d I
  obtain ⟨pre,post,eq⟩ : ∃pre post,((pad_).side d).map (sheet (c:=c) v₀ d)=
      pre++(key (rimSide c d)::(I.side d).map key)++key (rimStop c d)::post := by
    rw [e,st.ready.1,c.code.side,l]
    simp only [List.map_cons,List.map_append,List.map_map,List.map_nil,List.append_assoc,List.cons_append,
      List.nil_append]
    exact ⟨[_,_,_],_::_,rfl⟩
  dsimp only at rows
  rw [eq] at rows
  have path := ((links_append ..).mp ((links_append ..).mp rows).1).2
  have lift (xs : List ℕ) (stop : ℕ) (path : SourceSplice.Links heap_ 1 xs (.ptr stop)) :
      SourceSplice.Links h 1 (xs.map ρ) (.ptr (ρ stop)) := by
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      refine ⟨?_,ih path.2⟩
      cases xs with
      | nil => exact lay.more _ _ _ (.inl rfl) path.1
      | cons y ys => exact lay.more _ _ _ (.inl rfl) path.1
  simpa only [List.map_cons,List.map_map,Function.comp_apply,key] using lift _ (key (rimStop c d)) path

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
