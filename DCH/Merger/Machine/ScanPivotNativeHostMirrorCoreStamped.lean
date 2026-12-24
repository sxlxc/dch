module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreStreams
public import DCH.JoinDelete.ExtractorCache
public import DCH.Merger.Machine.ReplaceRoomImage
import Mathlib.Tactic

/-! Preservation of the operational source and bridge layout while attaching new shortcut books. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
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



open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)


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


open HeapFrame (Names)
variable {φ : Names}

open BridgeCode.Capture
variable {chains : Bool → List Cell} {room : Point → Bool → ℕ} {slots : Bool → Point → Bool → Option ℕ}
variable {W : SourceImage I} {entry after : Mem}

local notation "hidden_" => (v₀.core.raw.store.source)
local notation "tip_" => (c.code.top (c.outer.pad I) ∅ p)
local notation "data_" => (L.map (c.code.cell ∅ d))
local notation "bound_" => (φ (address c v₀ I p))

variable {α : Fin 185 → Word} {β : Fin 3 → Word} {P₁ : Routine 192 9}

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

variable {δ : Tie.Dust} {caller : Mem}

open ClippedLookup Overlay ApplyShortcuts SpliceView

local notation "initial_" => List.toFinset (Inputs.side I d)
local notation "fixed_" => List.toFinset (Inputs.side I (!d))
local notation "nextSide_" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
local notation "occupied_" => (footprint home_ lh_ rh_ al_ br_ handles_)
variable {H : Finset Shortcut} {marks : List MarkedVertex}

open EqualityIndex BridgeCode.CertificateDifference

variable {manager : Direct.Active I}

/-- New clip rows only modify the final field of existing bridge
rooms. All primary source and handle records are retained verbatim. -/
structure Stamped (W : SourceImage I) (φ : Names) (h k : Storage) : Prop where
  footprint_ : ∀i∈footprint (φ W.root) (φ W.l) (φ W.r)
    (W.A.map (cell φ)) (W.B.map (cell φ)) (book φ W), k.lookup i=h.lookup i
  other : ∀i (f : Fin 9),f≠8 → ∀w,read h i f=some w → read k i f=some w

variable {atlas : Atlas I (relocated φ W)}

theorem Stamped.links (st : Stamped W φ h k) {f : Fin 9} {ns : List ℕ} (ne : f≠8)
    (ls : SourceSplice.Links h f ns .nil) : SourceSplice.Links k f ns .nil := by
  induction ns with
  | nil => trivial
  | cons i ns ih => exact ⟨st.other _ _ ne _ ls.1,ih ls.2⟩

theorem Stamped.mixed (st : Stamped W φ h k)
    (old : atlas.Stored h (locate handles_) pre_) : atlas.Stored k (locate handles_) pre_ := by
  refine ⟨?_,fun side x m => st.other _ _ (by decide) _ (old.backlink side x m)⟩
  intro side c m
  have slots := old.slots side c m
  refine ⟨st.other _ _ (by decide) _ slots.first,st.other _ _ (by decide) _ slots.second,
    fun f e => st.other _ _ (by decide) _ (slots.empty f e),?_⟩
  intro f x e
  have used := slots.used f x e
  exact ⟨st.other _ _ (by decide) _ used.edit,st.other _ _ (by decide) _ used.keep,
    st.other _ _ (by decide) _ used.target⟩

open ExtractorInstall (ready_copy cacheRows)

theorem Stamped.portal (st : Stamped W φ h k) (old : Portal W φ h atlas) : Portal W φ k atlas := by
  refine ⟨?_,⟨st.links (f:=6) (by decide) old.chain.forward,st.links (f:=1) (by decide) old.chain.backward⟩,
    st.mixed old.mixed,?_,old.private_,old.unique⟩
  · refine ready_copy old.ready ?_ ?_
    · intro i hi
      apply st.footprint_
      simp only [cacheRows,Alignment.addresses,footprint,List.mem_append,List.mem_cons,List.not_mem_nil] at hi ⊢
      tauto
    intro c hc
    obtain ⟨r,lk,x,y⟩ := (Retained.payload_old old.ready hc).2
    have mem : c.base∈occupied_ := by
      simp only [footprint,List.mem_cons,List.mem_append]
      exact .inr (.inr (.inr (.inl (.inr (List.mem_map_of_mem hc)))))
    exact ⟨_,(st.footprint_ _ mem).trans lk,x,y⟩
  intro side c m f
  exact st.other _ _ (by cases side <;> cases f <;> decide) _ (old.lost side c m f)

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
