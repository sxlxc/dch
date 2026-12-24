module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Hardware
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open FingerTree24Mut (Step)
open Second.Direction (Keeps bit)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData} {pins : List ℕ}

variable {g : Heap} {z : SiteData} {p : Word} {is : List ℕ}

theorem Body.clean (a : Body f z) (off : z.addr ∉ f) :
    Clean (f.insert z.addr (siteRow z p w)) z := by
  have data := a.mono (Divide.include_insert off (siteRow z p w))
  exact ⟨⟨_,_,Finmap.lookup_insert _⟩,data.low.1,data.high.1,
    fun l m => m.elim (data.low.2 l) (data.high.2 l),data.sub,data.suspended⟩

inductive Kept (f : Heap) : Heap → Word → List SiteData → Prop
  | nil : Kept f f .nil []
  | cons {g u xs z p} (tail : Kept f g u xs) (data : Body g z) (fresh : z.addr ∉ g) :
      Kept f (g.insert z.addr (siteRow z p u)) (.ptr z.addr) (z::xs)

theorem Kept.rows (out : Kept f h w zs) :
    Seed.Contains f h ∧ w = front (zs.map SiteData.addr) ∧ ∀ z ∈ zs, Clean h z := by
  induction out with
  | nil => exact ⟨fun _ _ lk => lk,rfl,by simp⟩
  | @cons g u xs z p _ data fresh ih =>
    have inc := Divide.include_insert fresh (siteRow z p u)
    refine ⟨fun _ _ lk => inc _ _ (ih.1 _ _ lk),rfl,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact data.clean fresh
    exact (ih.2.2 _ m).mono inc

theorem Kept.region (out : Kept f h w zs) : Region h f (zs.map SiteData.addr) := by
  induction out with
  | nil => exact identical _
  | cons _ _ fresh ih => exact ih.insert fresh _

theorem Kept.layout (out : Kept g h w zs)
    (a : Region g f (zs.flatMap payloadRows ++ is)) : Region h f (zs.flatMap SiteData.ids ++ is) := by
  induction out generalizing is with
  | nil => exact a
  | @cons k u zs z p prior _ off ih =>
    rw [List.flatMap_cons,List.append_assoc] at a ⊢
    have step := (ih a.swap).swap.insert off (siteRow z p u)
    rw [site_parts,List.cons_append,List.append_assoc]
    simpa only [payloadRows,List.append_assoc] using step

open Second.Pinned

/-- The descriptor footprint follows the physical candidate tape. -/
inductive Packed (f : Heap) (x : Data) (side : Bool) (τ : Params) :
    Heap → Word → List (HeldSegment S D tab) → List ℕ → Prop
  | nil : Packed f x side τ ∅ .nil [] []
  | cons {h w next bs block j pins} (tail : Packed f x side τ h next bs pins)
      (data : Rooted j f x side τ block) (fresh : j.addr ∉ h) :
      Packed f x side τ (h.insert j.addr (j.packed w next)) (.ptr j.addr)
        (block::bs) (pinsFor j ++ pins)

theorem Packed.mono (tape : Packed f x side τ h w blocks pins) (inc : Seed.Contains f g) :
    Packed g x side τ h w blocks pins := by
  induction tape with
  | nil => exact .nil
  | cons _ data fresh ih => exact .cons ih (data.mono inc) fresh

theorem Packed.tape (tape : Packed f x side τ h w blocks pins) :
    Tape f x side τ h w blocks := by
  induction tape with
  | nil => exact .nil
  | cons _ data fresh ih => exact .cons ih data.toReady fresh

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
