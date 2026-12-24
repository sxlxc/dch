module

public import DCH.Hull.ChartEpochTicketMutation
import Mathlib.Tactic

/-! A resident erase changes the actual owner only. The same run pays the deletion price and leaves no increase in resident capacity. -/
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

variable {A : ArchiveRows}
variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

theorem Registered.shrink (old : Registered Y a idx cs m c f A)
    (step : Transition c.registry c.extra c.pages c.page c.point m.heap k f g
      (BucketMemory.erase hp.toVerticalHeap c.point idx.db l).ret) :
    c.space k g≤c.space m.heap f := by
  have ok := BucketMemory.erase_ok _ _ _ old.valid old.distinct l
  unfold Config.space
  rw [step.overhead_eq]
  apply Nat.add_le_add_left
  apply Transition.population_le old.align step
  intro u
  apply Finset.card_le_card
  intro p mem
  obtain ⟨i,owner,coord⟩ := (ok.1.2.2 p u).mp mem
  rw [ok.2.2.2.1] at owner
  by_cases e : i=l
  · simp [e] at owner
  rw [Function.update_of_ne e] at owner
  exact (old.valid.2.2 _ _).mpr ⟨i,owner,coord⟩

theorem Registered.remove {keep : BlockImage j → Prop} (S : Scratch Y)
    (prior : Registered Y a idx cs ⟨s.extra,h⟩ c f A keep)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (line : c.line l) (arg : s.reg (port 3)=.ptr (c.registry.nodes.address (.line l))) :
    let dest := idx.db.links.actual.owner l
    let next := (one a idx (.erase l)).ret.data
    ∃t k g n,S.remove.Runs s t n (s.size+roomPeak f c.page dest) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ S.Fixed s t ∧
      Registered Y a next cs ⟨t.extra,k⟩ c g A keep ∧
      Transition c.registry c.extra c.pages c.page c.point h k f g next.db ∧
      c.space k g≤c.space h f ∧ n+c.assets g≤c.assets f+roomCost f c.page true dest+198 := by
  obtain ⟨t,n,go,regs,g,step,work⟩ := S.runs s (prior.joint.attach eq) prior.align prior.valid line arg
  have keep : BucketMemory.Native.Historical.Preserves frame t.heap := by
    intro i row rd
    exact (step.foreign prior.joint.live eq apart i (Finmap.mem_of_lookup_eq_some rd)).1.trans rd
  obtain ⟨k,post,dis⟩ := Buckets.First.extract keep
  have cut := step.restrict prior.joint.live eq apart post dis
  obtain ⟨new_,ready⟩ := prior.erase regs cut
  exact ⟨t,k,g,n,go,post,dis,regs,new_,ready,prior.forget.shrink cut,work⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
