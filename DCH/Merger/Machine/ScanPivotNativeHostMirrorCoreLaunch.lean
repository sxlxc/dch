module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSetup
import Mathlib.Tactic

/-! The launch program also preserves the two coded header parent fields. A shared placement therefore admits full physical source entry as soon as linking finishes. -/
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

namespace Mirror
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

namespace Core

theorem active_head (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (g : Bool) (q : Point) (m : q∈I.side g) (d : Bool) :
    headers (hidden_).l (hidden_).r d≠Port.source c v₀ g q := by
  obtain ⟨_,_,st,_⟩ := state
  obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
  have present : c.code.cell ∅ g q∈(pad_).side g := by
    rw [st.ready.1]
    exact Bordered.padded _ (row fits m)
  obtain ⟨x,hit,eq⟩ := ready.find present
  have b : v₀.core.raw.base g x.point=x.base := ready.base_id hit
  have key : x.base=Port.source c v₀ g q := by rw [←b,eq];rfl
  intro same
  have hdr : Port.source c v₀ g q∈[(hidden_).root,(hidden_).l,(hidden_).r] := by
    rw [←same];cases d <;> simp [headers]
  exact ready.reserved hdr (List.mem_append_right _ (key ▸
    List.mem_map_of_mem (f:=Cell.base) (Retained.side_in hit)))

theorem launch_runs {frame : Storage}
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (initial : Stored D dir l r A B I loc frame)
    (placed : HeapFrame.Embeds φ frame heap_ s.heap) (root : s.reg 9=.ptr dir)
    (coded : s.reg 6=.ptr (φ (hidden_).root)) (ne : ∀d,headers l r d≠dir) :
    ∃t,launch.Runs s t (16*(I.left.length+I.right.length)+90) ((heap_).keys.card+frame.keys.card) ∧
      t.heap.keys=s.heap.keys ∧ Resident hidden_ φ t.heap ∧ Housing c v₀ φ D dir l r A B I loc t.heap := by
  have ext : Extends frame s.heap := placed.callerRow
  have plane := active_image placed (keys_active initial)
  obtain ⟨t,run,keys,v,housed,off⟩ := Mirror.launch_runs state fits dis
    (Init.Stored_copy initial ext) plane (fun _ _ rd => projected_read placed rd) (of_overlay placed) root coded ne
  refine ⟨t,run.mono le_rfl placed.card.le,keys,⟨v,?_⟩,housed⟩
  intro d
  have data := state
  obtain ⟨_,_,st,_⟩ := data
  obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
  have field := ready.directory.parent d
  have old := Retained.read_live field
  have outside := placed.separate _ old
  have prior := keys_active initial
  have clear := off _ (placed.member old) (fun eq => outside (eq ▸ prior.root _ List.mem_cons_self))
    (fun g q hq => ⟨φ.injective.ne (active_head state fits g q hq d),fun eq => outside
      (eq ▸ prior.handle q (by
        obtain ⟨_,b⟩ := initial.1.index
        rw [List.map_append,b.left,b.right]
        cases g;exact List.mem_append_left _ hq;exact List.mem_append_right _ hq))⟩)
  change t.heap.lookup (φ (headers (hidden_).l (hidden_).r d))=_ at clear
  rw [FingerTree.Code.read,clear]
  exact projected_read placed field

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
