module

public import DCH.Hull.ChartEpochTicketFleet
public import DCH.Hull.ChartLineResident
import Mathlib.Tactic

/-! Carry the resident index through ticket registration and the entire block promotion. The nonresident frame may grow at both steps. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

open Buckets
open BucketMemory.Native (storage)

variable {b : Config} {B : TicketBook} {w book held z next_ old_ new_ mid inner_ : Rows 6}
  {xs : List ℕ} {owner : Point → ℕ}

theorem Residents.promote (prior : Residents c f idx h w book td xs)
    (safe : Outside c h w book td xs) (hit : i∈td.ids)
    (eq : old_=h ∪ frame) (dis : h.Disjoint frame)
    (rep : Lines.Stored c old_ idx.db.links B) (name : c.point=B.decode)
    (add : Lines.Change c b old_ mid idx.db.links i ((B.intern p).ret.tag p) p)
    (more : Lines.Extension old_ book held) (start : mid=w ∪ (held ∪ inner_))
    (last : new_=z ∪ (next_ ∪ inner_)) (apart : z.Disjoint (next_ ∪ inner_))
    (sep : next_.Disjoint inner_) (cut : new_=k ∪ frame)
    (installed : Lines.Stored (withBook b (B.intern p).ret) k idx.db.links (B.intern p).ret)
    (cells : Lines.Cells (withBook b (B.intern p).ret) (B.intern p).ret k next_ owner)
    (off : ∀l∈z,l∉storage b.registry)
    (away : Outside (withBook b (B.intern p).ret) k z next_ td xs) :
    Residents (withBook b (B.intern p).ret) f idx k z next_ td xs ∧
      (∀l∈c.area f,k.lookup l=h.lookup l) := by
  have active : i∈td.area := Finset.mem_union_left _ hit
  have sub : h.keys⊆old_.keys := by rw [eq,Finmap.keys_union];exact Finset.subset_union_left
  obtain ⟨ret,_⟩ := Lines.return_heap add more start last apart sep (safe.away (.inl active)).1
  have free (l) (hl : l∈c.area f) : Lines.SeparateAt w book l :=
    ⟨fun x => prior.away l (.inl x) hl,fun x => prior.away l (.inr (.inl x)) hl⟩
  have same (l) (hl : l∈c.area f) : k.lookup l=h.lookup l := by
    have live := prior.joint.live hl
    have kept := ret.rows l (sub live) (free l hl)
      (fun e => prior.away i (.inr (.inr (.inl active))) (e ▸ hl))
    rw [cut,Finmap.lookup_union_left_of_not_in (dis l live),eq,Finmap.lookup_union_left live] at kept
    exact kept
  obtain ⟨valid,distinct⟩ := rep.extend name prior.valid prior.distinct p
  obtain ⟨row,rd,_,x,y⟩ := (cells.all_ p (B.intern_ok p).2.1).forward
  have joint := add.resident prior.joint rep name
    ⟨installed.registry,installed.closed,installed.bound⟩ ⟨row,rd,x,y⟩ same sub
  refine ⟨⟨joint,add.align prior.align,valid,distinct,?_⟩,same⟩
  intro l mem hl
  rcases Finset.mem_union.mp hl with live|reg_
  · change l∈ResidentFleet.region b.pages f at live
    rw [add.pages.1] at live
    have was : l∈c.area f := Finset.mem_union_left _ live
    have clean := ret.off l (sub (prior.joint.live was)) (free _ was)
    exact mem.elim clean.1 (fun alt => alt.elim clean.2 (fun q => prior.away l (.inr (.inr q)) was))
  · have clear := away.clean l (.inr (.inr reg_))
    exact mem.elim (fun x => off _ x reg_) (fun alt => alt.elim
      (fun x => cells.apart _ x reg_) (fun q => q.elim clear.2.1 clear.2.2))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
