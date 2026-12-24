module

public import DCH.Hull.ChartSlotEraseHidden
import Mathlib.Tactic

/-! A canonical incidence link is present exactly on the current upper chain of the owner block. This distinguishes hidden deletion even for retained actual entries and ties. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open IntervalTree Maintenance Lifted Filter ChainTree

theorem canonical_in_slot {U : Type} {E : ℕ→ℕ} {A : Instance U E}
    {point : ℕ→Point} {tag : Point→ℕ}
    (s : Dynamic hs A hp point tag j) (r : Route (epochHeight j)) (p : Point)
    (active : r∈s.outer.epoch.head.ranks.flatten)
    (belongs : p∈(s.outer.epoch.head.blocks.get r).lines) :
    s.index.db.links.canonical.owner (tag p)≠none ↔
      p∈UpperChain (s.outer.epoch.head.blocks.get r).lines := by
  let f := s.outer
  let view := f.store.view f.valid
  let slots := f.epoch.head.ranks.flatten
  let rest := slots.erase r
  let frame := rest.map view
  let cur := view r
  have perm : slots.Perm (r::rest) := List.perm_cons_erase active
  have both : (f.store.views f.valid).Perm (cur::frame) := perm.map view
  have sep : separate (cur::frame) :=
    (List.Perm.pairwise_iff (fun {a b : Catalog.View (rankBudget j)} (h : Disjoint a.lines b.lines) =>
      h.symm) both).mp (frame_separate f)
  have outside := (List.pairwise_cons.mp sep).1
  have stage := s.staged.congr (ys:=payloads frame++cur.payloads)
    (fun _ => ((both.flatMap_right Catalog.View.payloads).trans List.perm_append_comm).mem_iff)
  obtain ⟨act,_,pub⟩ := stage.valid
  have read : s.index.db.links.canonical.owner (tag p)≠none ↔
      tag p∈reportHandles tag (payloads frame++cur.payloads) := by
    rw [mem_reportHandles]
    constructor
    · intro ne
      obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp ne
      exact ⟨(s.index.bounds (tag p),act (tag p)),(pub _ _).mp (by simp [readRecord,hu])⟩
    · rintro ⟨q,m⟩ h
      have hit := (pub _ _).mpr m
      simp [readRecord,h] at hit
  have decode (a) (ha : a∈cur::frame) (x) (hx : x∈a.lines) : point (tag x)=x :=
    s.tickets _ ((frame_covered f) ▸ mem_covered.mpr ⟨a,both.mem_iff.mpr ha,hx⟩)
  have decode_p := decode cur List.mem_cons_self _ belongs
  rw [read,handles_append,
    show reportHandles tag cur.payloads=(UpperChain cur.lines).map tag from block_handles cur.part tag]
  constructor
  · intro m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨a,ha,eq⟩ := frame_member h
      obtain ⟨v,cv,av⟩ := mem_covered.mp ha
      have same : a=p := (decode v (List.mem_cons_of_mem _ cv) _ av).symm.trans
        ((congrArg point eq).trans decode_p)
      exact (Finset.disjoint_left.mp (outside v cv) belongs (same ▸ av)).elim
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      have same : x=p := (decode cur List.mem_cons_self _ (upperVertices_subset _ (mem_upperChain.mp hx))).symm.trans
        ((congrArg point eq).trans decode_p)
      exact same ▸ hx
  · intro m;exact List.mem_append_right _ (List.mem_map.mpr ⟨p,m,rfl⟩)

theorem canonical_visible (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :
    v.data.idx.db.links.canonical.owner (v.book.tag p)≠none ↔ Visible v p live := by
  obtain ⟨s,ps,sc,cs,tm,prim,frame,tr,_⟩ := v.data.history
  have chains := Perturb.upperChain_lift ps.toFinset (Perturb.serialError v.book.tag)
    (fun x _ => Perturb.serialError_tendsto v.book.tag x)
  obtain ⟨η,⟨c⟩,hη⟩ := (tr.comparison.and chains).exists
  let f := pointEquiv c.order
  let r := Slot.target v p live
  let S := (s.outer.epoch.head.blocks.get r).lines
  have good := coherent_of ps.toFinset f (fun _ m => c.specializes _ m) hη
  have act : r∈c.other.outer.epoch.head.ranks.flatten := by
    rw [c.frames.ranks,frame];exact Slot.target_active v p live
  have member : p∈S := by unfold S;rw [frame];exact target_member v p live
  have map : f p∈(c.other.outer.epoch.head.blocks.get r).lines := by
    rw [c.frames.sets];exact Finset.mem_image_of_mem f member
  have eq := canonical_in_slot c.other r (f p) act map
  have proj : v.data.idx.db.links.canonical.owner=c.other.index.db.links.canonical.owner :=
    congrArg (fun z : Maintenance.Mutable V => z.db.links.canonical.owner) c.project
  have entry : (v.book.tag ∘ Relabel.point c.order.toOrderEmbedding) (f p)=v.book.tag p :=
    congrArg v.book.tag (f.left_inv p)
  rw [entry,c.frames.sets,good S (fun _ m => tr.plain.live (slot_subset s.outer r m))] at eq
  rw [proj,eq]
  unfold Visible
  change f p∈(UpperChain (s.outer.epoch.head.blocks.get r).lines).map f ↔ _
  rw [frame]
  exact List.mem_map_of_injective f.injective

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
