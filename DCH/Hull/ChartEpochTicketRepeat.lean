module

public import DCH.Hull.ChartEpochTicketResume
import Mathlib.Tactic

/-! A hidden deletion is a complete call on the shared heap. The work bound includes the resident service, cursor tests and final reset of the local allocation list. -/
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

def Scratch.delete (S : Scratch Y) (pub : Routine (9+K) 6) :=
  Routine.seq (port 0) (.seq (port 0) (handoff W.erase Y.branch) (S.driver pub).program)
    (resume W).code

theorem Bank.Active.start (Y : Bank W) (hs : Merger.Spec ops rep φ C) (hp : Parametric.Heap V D) :
    Y.Active (Tagged.init hs hp.toVerticalHeap 256).ret ⟨fun _ => .nil,∅⟩ (Bank.blank 256)
      Bank.firstFleet ∧ (Bank.blank 256).assets Bank.firstFleet=0 :=
  ⟨⟨none,Y.equipped_empty hs hp _ _ (.inl ⟨rfl,rfl⟩) (fun _ _ => rfl)⟩,
    Bank.firstFleet_assets _⟩

theorem Bank.Active.reset (Y : Bank W) (hs : Merger.Spec ops rep φ C) (hp : Parametric.Heap V D)
    (j : ℕ) : Y.Active (Tagged.init hs hp.toVerticalHeap j).ret ⟨W.header.emptyRegs j,∅⟩
    (Bank.blank j) Bank.firstFleet ∧ (Bank.blank j).assets Bank.firstFleet=0 :=
  ⟨⟨none,Y.equipped_empty hs hp j _ (.inr (by simp [Header.emptyRegs]))
    (fun _ ne => by simp [Header.emptyRegs,ne])⟩,Bank.firstFleet_assets _⟩

theorem Bank.Active.occupancy (prior : Y.Active a m c f) :
    c.area f⊆m.heap.keys ∧ m.heap.keys.card≤c.space m.heap f :=
  prior.elim fun _ old => old.occupancy

theorem Bank.Active.delete_hidden (S : Scratch Y) (pub : Routine (9+K) 6)
    (prior : Y.Active a ⟨s.extra,h⟩ c f) (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (miss : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    let dest := a.data.idx.db.links.actual.owner (a.book.tag p)
    ∃t k g n,(S.delete pub).Runs s t n (s.size+5+roomPeak f c.page dest) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Y.Active b ⟨t.extra,k⟩ c g ∧
      t.extra (Y.saved 19)=.nil ∧ c.space k g≤c.space h f+5 ∧
      n+c.assets g≤c.assets f+Epoch.Registry.rate*(j+1)+8*j+385+roomCost f c.page true dest := by
  obtain ⟨scope,old⟩ := prior
  obtain ⟨u,k,g,n,go,heap,apart,post,_,space,paid⟩ :=
    old.erase_hidden S pub eq dis p big live arg miss
  obtain ⟨again,stop⟩ := post.resume
  have full := Routine.seq_runs (port 0) go (resume_runs W u)
  exact ⟨_,_,_,_,full.mono le_rfl (max_le le_rfl go.output_size),heap,apart,again,stop,space,by omega⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
