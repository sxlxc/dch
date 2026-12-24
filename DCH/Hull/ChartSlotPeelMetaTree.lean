module

public import DCH.Hull.ChartSlotPeelMeta
import Mathlib.Tactic

/-! Every surviving recursive layer still has its original merger certificate after base edits. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

theorem Meta.owned (out : Meta G K) (old : Extends J G) (idx : Prepare.Operand.Index.Indexed q)
    (hi : n∈q.issued.ownedRows) : (slice G J K).lookup n=J.lookup n :=
  (out.restrict old).same _ (q.owned_live n hi) (neq_base (.inl rfl) (mounted_address idx hi))

def Meta.remount (out : Meta G K) (old : Extends J G) (q : Wire.Mounted H J d S T A B i j child leaf root)
    (idx : Prepare.Operand.Index.Indexed q) : Wire.Mounted (slice G H K) (slice G J K) d S T A B i j child leaf root where
  before := q.before
  after_ := q.after_
  issued := q.issued
  extends_ := slice_frame q.extends_ (slice_more G H K)
  fresh_ := by
    intro a ha live
    rcases (slice_keys.mp live).2 with earlier|⟨b,coord⟩
    · exact q.fresh_ a ha (earlier (extends_mem old (q.owned_live _ ha)))
    have eq := out.owned old idx ha
    rw [slice_inside (slice_keys.mpr ⟨(slice_keys.mp live).1,.inr ⟨b,coord⟩⟩)] at eq
    apply mounted_address idx ha b
    rw [Wire.word,FingerTree.Code.read,←eq]
    exact coord
  read := fun _ ha => (out.owned old idx ha).trans (q.read _ ha)

  coords := by
    intro a x y xx yy
    obtain ⟨u,v⟩ := q.coords a x y xx yy
    obtain ⟨r,rd,eq⟩ := Option.map_eq_some_iff.mp u
    have base : Base J ⟨0,a,(x,y)⟩ :=
      ⟨r,rd,eq,by simpa [Wire.word,FingerTree.Code.read,rd] using v⟩
    obtain ⟨b,hb,c,e⟩ := (out.restrict old).point _ base
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,hb,c⟩,Option.map_eq_some_iff.mpr ⟨_,hb,e⟩⟩

theorem Meta.project (out : Meta G K) (tree : Family hs ranks pool d H l node X)
    (old : Extends H G) : Family hs ranks pool d (slice G H K) l node X := by
  induction tree with
  | @tip h b node X live mem space =>
    have change := out.restrict old
    have clear : Clear h (slice G h K) b.lines := change.clean
    obtain ⟨th,count⟩ := change.thread live
    refine .tip ⟨th,⟨th.cells,live.hull.points,live.hull.handles⟩,count,?_⟩
      ⟨mem.unit,mem.small,?_,mem.away,mem.detached,mem.controller.trans change.keys,mem.reserve⟩
      (space.trans change.keys)
    · intro x hx
      rw [live.hull.handles x hx]
      exact tip_clear live mem.bottom clear x hx
    exact fun x hx => (clear.cell live.hull hx 5 (by decide)).trans (mem.bottom x hx)

  | branch points size balanced fork first second apart live idx ih₁ ih₂ =>
    let mount := out.remount old fork idx
    have prior := fork.extends_.trans old
    refine .branch points size balanced mount (ih₁ prior) (ih₂ prior) apart
      ⟨mount.parent.level,mount.currentImage.upperHull,
        Option.map_eq_some_iff.mpr ⟨_,mount.parent.data,rfl⟩,?_⟩ idx
    intro x hx
    rw [mount.currentImage.upperHull.handles x hx]
    exact fork_clear fork (out.restrict old).clean (family_clear first
      ((out.restrict old).clean.restrict fork.extends_ (Finset.Subset.refl _)))
      (family_clear second ((out.restrict old).clean.restrict fork.extends_ (Finset.Subset.refl _))) x hx

theorem Meta.tree (out : Meta H K) (tree : Family hs ranks pool d H l node X) :
    Family hs ranks pool d K l node X := by
  simpa only [slice_all] using out.project tree (Extends.refl H)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
