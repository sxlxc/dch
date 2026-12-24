module

public import DCH.Hull.ChartSlotPeelAnchorPath
public import DCH.Hull.ChartSlotPeelShelterPeer
public import DCH.Hull.ChartSlotGrovePeerSibling
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! Keep exact resident books on all untouched siblings. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

open Charged (Ledger)
open Compact.Zig.RimDelete (count_delta visible_count)
open JoinDelete (inputsAt)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
local notation "size_" => Compact.Zig.RimDelete.count
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)
local notation "input_" => (packet v.chosen.lines p)
variable {e e' : Ledger} {ticks high : ℕ}
variable {rate : ℕ} {st : Option Ledger}

variable {r : Block rep}
variable {db da lb rb : Archive}
theorem peer_book {R : Finset Point}
    (q : Wire.Mounted H J d S T A B i j child leaf root)
    (old : Extends J K) (idx : Indexed q)
    (sep : Disjoint (S∪T) R) (sound : Prepare.Sound K L R)
    (mode : Attached q st) :
    Attached (peer q old idx sep sound) st := by
  let now := peer q old idx sep sound
  have copy (a : ℕ) (hi : a∈q.fork.ownedRows) (f : Fin 9) :
      Wire.word (slice K J L) a f=Wire.word J a f :=
    (now.single a hi f).trans (q.single _ hi f).symm
  cases st with
  | none => trivial
  | some e =>
    obtain ⟨active,manager⟩ := mode
    refine ⟨⟨active.1.copy ?_,active.2.copy ?_⟩,manager⟩
    · exact fun _ h f _ => copy _ (q.private_ (List.mem_append_left _
      (private_addr q.lower_ready (List.mem_map_of_mem h)))) f
    exact fun _ h f _ => copy _ (q.private_ (List.mem_append_right _
    (private_addr q.upper_ready (List.mem_map_of_mem h)))) f

theorem Tree.peer_tree (out : Prepare.Sound K L S) (tree : Tree rate hs ranks d H l node X db funds)
    (old : Extends H K) (sep : Disjoint l.lines S) :
    Tree rate hs ranks d (slice K H L) l node X db funds := by
  induction tree with
  | @tip _ h b node X live mem =>
    have clear := out.clear_at old sep
    obtain ⟨th,count⟩ := tip_thread live old out sep
    have sub : h.keys⊆(slice K h L).keys := fun _ hi =>
      slice_keys.mpr ⟨out.keys (extends_mem old hi),.inl (fun _ => hi)⟩
    refine .tip ⟨th,⟨th.cells,live.hull.points,live.hull.handles⟩,count,?_⟩
      ⟨mem.unit,mem.small,?_,mem.away,mem.detached,mem.controller.trans sub,mem.reserve⟩
    · intro x hx
      rw [live.hull.handles x hx]
      exact tip_clear live mem.bottom clear x hx
    exact fun x hx => (clear.cell live.hull hx 5 (by decide)).trans (mem.bottom x hx)
  | branch points size balanced fork left right apart live idx mode supply ih₁ ih₂ =>
    rw [points] at sep
    let mount := peer fork old idx sep out
    have first := ih₁ (fork.extends_.trans old) (Disjoint.mono_left Finset.subset_union_left sep)
    have second := ih₂ (fork.extends_.trans old) (Disjoint.mono_left Finset.subset_union_right sep)
    refine .branch points size balanced mount first second apart
      ⟨mount.parent.level,mount.currentImage.upperHull,
        Option.map_eq_some_iff.mpr ⟨_,mount.parent.data,rfl⟩,?_⟩ idx (fun h => ⟨peer_book fork old idx sep out (mode h).1,(mode h).2⟩) supply
    intro x hx
    rw [mount.currentImage.upperHull.handles x hx]
    have clear := out.clear_at old sep
    exact fork_clear fork clear (family_clear left.family
      (clear.restrict fork.extends_ Finset.subset_union_left))
      (family_clear right.family (clear.restrict fork.extends_ Finset.subset_union_right)) x hx


theorem peer_slice (sound : Prepare.Sound K J v.chosen.lines) (orig : Extends H K)
    (other : Sibling rate v v.prior db funds) :
    Sibling rate v (slice K v.prior J) db funds :=
  Tree.peer_tree sound other (v.pair.extends_.trans orig) (by
    unfold Layer.other Layer.chosen
    cases h : v.side
    · exact v.apart.symm
    exact v.apart)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
