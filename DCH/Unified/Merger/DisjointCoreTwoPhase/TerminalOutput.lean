module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.IdleRun
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SelectionBill
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

variable {side : Bool}

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
open Overlay

variable {s : State} {d : WindowData} {I J : Inputs} {K G : Finset Point}
    {old : ℕ} {xs ys : List SiteData} {L : List Point}
    {A B : Params → List Point} {U V : Params → Finset Shortcut}

/-- Closing an empty site changes no endpoint or source location. -/
theorem Archive.Publication.close_empty {τ : Params} {a b : List Point} {g : Finset Shortcut}
    (pre : Archive.Publication τ a b g xs) :
    Archive.Publication τ a b g (xs.map Phase.sealEmpty) := by
  obtain ⟨chain,pieces,cols,rows,models⟩ := pre.layout
  refine ⟨chain,pieces,cols,?_,models⟩
  unfold Archive.Records at rows ⊢
  generalize pieces.flatMap _ = pairs at rows ⊢
  clear pre
  induction rows with
  | nil => exact .nil
  | cons m _ ih => exact .cons m ih

def Oriented (x : Data) (side : Bool) (zs : List SiteData) :=
  ∀ z ∈ zs, ∀ b ∈ [z.lo,z.hi], b.kind = .established →
    ∀ l ∈ b.line, ∀ a ∈ l.hitA, ∀ c ∈ l.hitB,
      x.segment (!side) a a c ∨ ∃ k ∈ x.cuts (!side), k.left = a ∧ k.right = c

theorem Oriented.close_empty {x : Data} {side : Bool} (b : Oriented x side xs) :
    Oriented x side (xs.map Phase.sealEmpty) := by
  intro z mem
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
  exact b v m

theorem close_empty_selected (zs : List SiteData) :
    selectedSites (zs.map Phase.sealEmpty) = selectedSites zs := by
  unfold selectedSites
  rw [List.flatMap_map]
  rfl

theorem twoPhaseCoreRoutine_runs_resolved (side : Bool) {x : Data}
    (input : OpenedFrame s d J G old (xs ++ ys))
    (nil : saved s (Emit.source 2) = .nil)
    (cells : ∀ z ∈ xs ++ ys, action z = .terminal ∧ z.inner = [])
    (oldMarks : selectedSites (xs ++ ys) ⊆ selectedSites d.windowSites)
    (geo : ∀ᶠ τ in levels, (painted τ J G).equalities ⊆ (painted τ I K).equalities)
    (left : ∀ᶠ τ in levels, Archive.Publication τ (A τ) (B τ) (V τ) xs)
    (right : ∀ᶠ τ in levels, Archive.Publication τ (B τ) (A τ) (U τ) ys)
    (lo : Oriented x false xs) (hi : Oriented x true ys) :
    let ls := xs.map Phase.sealEmpty
    let rs := ys.map Phase.sealEmpty
    ∃ t work, (twoPhaseCoreRoutine side).Runs s t work (s.size+1) ∧
      work + archiveReserve ls + archiveReserve rs +
        extra_core * (newlySelected d.windowSites ls rs).card ≤ archiveReserve (xs ++ ys) + C_tp ∧
      t.heap.keys = s.heap.keys ∧
      (∀ i ∉ (xs ++ ys).flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i) ∧
      Oriented x false ls ∧ Oriented x true rs ∧
      ∀ᶠ τ in levels, TwoPhaseOutput t τ (A τ) (B τ) (U τ) (V τ) ls rs [] I J K G L := by
  intro ls rs
  obtain ⟨t,work,go,bill,_,clean,hp,frame,f,_,queue⟩ :=
    twoPhaseCoreRoutine_runs_terminals side input nil cells
  have eq : ls ++ rs = (xs ++ ys).map Phase.sealEmpty := (List.map_append ..).symm
  have noNew : newlySelected d.windowSites ls rs = ∅ := by
    rw [newlySelected,eq,close_empty_selected]
    exact Finset.sdiff_eq_empty_iff_subset.mpr oldMarks
  refine ⟨t,work,go,?_,hp,frame,lo.close_empty,hi.close_empty,?_⟩
  · rw [← eq] at bill
    rw [show archiveReserve (ls ++ rs) = archiveReserve ls + archiveReserve rs by
      simp [archiveReserve]] at bill
    rw [noNew,Finset.card_empty,Nat.mul_zero,Nat.add_zero,Nat.add_assoc]
    exact bill
  filter_upwards [left,right] with τ a b
  exact ⟨a.close_empty.certified,b.close_empty.certified,by rw [eq];exact clean,
    ⟨f,f,queue⟩,geo.mono fun _ h => schedule_empty_iff.mpr h,Nat.zero_le _⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
