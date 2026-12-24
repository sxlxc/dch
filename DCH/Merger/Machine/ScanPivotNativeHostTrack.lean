module

public import DCH.Merger.Machine.ScanPivotNativeHostRows
import Mathlib.Tactic

/-! Clipping and relocating the doubly linked coded boundary retains both physical guards. The clip is a proof about existing rows and performs no traversal. -/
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

structure Track (h : Storage) (xs : List ℕ) (stop : ℕ) : Prop where
  rows : SourceSplice.Links h 6 xs (.ptr stop)
  nd : (xs++[stop]).Nodup

theorem clip {pre xs post : List ℕ} {last : Word}
    (path : SourceSplice.Links h 6 (pre++xs++stop::post) last)
    (nd : (pre++xs++stop::post).Nodup) : Track h xs stop := by
  have hit := ((links_append _ _ _).mp ((links_append _ _ _).mp path).1).2
  have tail : ((xs++[stop])++post).Nodup := by
    rw [List.append_assoc] at nd
    simpa only [List.append_assoc,List.singleton_append] using (List.nodup_append.mp nd).2.1
  exact ⟨hit,(List.nodup_append.mp tail).1⟩

theorem Track.move {xs : List ℕ} (path : Track h xs stop) (lay : Plane h ρ k) :
    Track k (xs.map ρ) (ρ stop) := by
  refine ⟨?_,by simpa only [List.map_append,List.map_cons,List.map_nil] using path.nd.map lay.inj⟩
  have rows := path.rows
  clear path
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih rows.2⟩
    cases xs with
    | nil => exact lay.ptr _ _ _ (.inr rfl) rows.1
    | cons y ys => exact lay.ptr _ _ _ (.inr rfl) rows.1

theorem tagged_track (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (ok : I.Legal)
    (lay : Plane heap_ ρ h) :
    Track h ((link_ before_)::I.visible.map link_) (link_ after_) := by
  have path := code_chain state fits ok
  obtain ⟨_,_,st,_⟩ := state
  have valid : v₀.core.raw.store.model.Valid := st.ready.2.1
  let handles := (pad_).visible.map v₀.core.raw.store.loc
  have nd : handles.Nodup := (Tie.Book.nodup pad_).map_on fun a ha b hb eq => LocatorTable.injOn valid.locators ha hb eq
  have rows : SourceSplice.Links heap_ 6 handles .nil := valid.bridge.shown.forward
  have sites : ∃pre post,handles=pre++(ref_ before_::I.visible.map ref_)++(ref_ after_)::post := by
    dsimp only [handles]
    rw [path]
    simp only [Rim.Frame.visible,Rim.Ends.wrap,List.cons_append,List.map_cons,
      List.map_nil,List.map_append,List.map_map,List.append_assoc]
    exact ⟨[_,_,_,_,_],[_,_,_,_,_],rfl⟩
  obtain ⟨pre,post,e⟩ := sites
  rw [e] at rows nd
  simpa only [List.map_cons,List.map_map,Function.comp_apply] using (clip rows nd).move lay

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
