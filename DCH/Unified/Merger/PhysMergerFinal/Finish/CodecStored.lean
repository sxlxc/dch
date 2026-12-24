module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecProgram
import Mathlib.Tactic

/-! The compressed core retains the logical graph as a witness. Replacing
a pointer by a scalar neither adds heap targets nor changes public names. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open TieBookWrapper (volume values Returned)
open DCH.JoinDelete.Physical (Directory)
variable {P : Invariant} {D E : Directory} {k : ℕ}

structure Stored (P : Invariant) (D : Directory) (root : ℕ) (I : Inputs)
    (K : Finset Point) (u : Name) (k : ℕ) (g : Heap) : Prop where
  layout : ∃ x h, FundedAt P D root I K u k h x ∧ HistoricalLayout x root I K u h ∧
    (TaggedCuts x) ∧ Compressed x h g

namespace Stored
variable (a : Stored P D root I K u k g)
include a

theorem root_mem : root ∈ g.keys := by
  obtain ⟨_,_,ready,_,_,pack⟩ := a.layout
  rw [pack.keys];exact ready.rep.root_mem

theorem space : g.keys.card ≤ C_spine * volume I := by
  obtain ⟨_,_,ready,_,_,pack⟩ := a.layout
  rw [pack.keys];exact ready.rep.live_space

theorem base : (∀ p ∈ I.points, D.base p ∉ g.keys) ∧ Set.InjOn D.base (↑I.points : Set Point) := by
  obtain ⟨_,_,ready,_,_,pack⟩ := a.layout
  rw [pack.keys];exact ready.rep.base_disjoint

theorem inj_loc : Set.InjOn u (Tie.Book.scope I) := by
  obtain ⟨_,_,ready,_⟩ := a.layout
  exact ready.rep.inj_loc

theorem locator_base : ∀ p ∈ I.visible, ∃ row, g.lookup (u p) = some row ∧
    row 0 = .ptr (D.base p) ∧ row 4 = TieBookWrapper.bit (Tie.leader I K p) := by
  obtain ⟨_,_,ready,_,_,pack⟩ := a.layout
  intro p mp
  obtain ⟨_,lk,f,s⟩ := ready.rep.locator_base p mp
  exact ⟨_,pack.read lk,(compress_other (by decide)).trans f,(compress_other (by decide)).trans s⟩

theorem closed_ptrs : ∀ i row, g.lookup i = some row → ∀ j : Fin 10, ∀ b, row j = .ptr b →
    b ∈ g.keys ∨ ∃ p ∈ I.points, b = D.base p := by
  obtain ⟨x,h,ready,_,_,pack⟩ := a.layout
  intro i row lk j b ptr
  rw [pack.lookup] at lk
  obtain ⟨_,rd,rfl⟩ := Option.map_eq_some_iff.mp lk
  rw [pack.keys]
  apply ready.rep.closed_ptrs _ _ rd j _
  by_cases ne : j ≠ 7
  · exact (compress_other ne).symm.trans ptr
  obtain rfl := not_not.mp ne
  by_cases hit : Deep x i
  · rw [compress_mark hit] at ptr;contradiction
  rwa [compress_keep hit] at ptr

theorem change (same : ∀ p ∈ I.points, E.base p = D.base p) : Stored P E root I K u k g := by
  obtain ⟨x,h,ready,lay,ends,pack⟩ := a.layout
  exact ⟨x,h,ready.change same,lay,ends,pack⟩

end Stored

theorem local_mark (a : Rows x root h) (m : Deep x i) : i ∈ h := by
  obtain ⟨d,pre,l,v,r,tail,eq,rfl,_⟩ := m
  obtain ⟨_,rd,_⟩ := a.cell d (pre++[l]) v (r::tail) (by simp [eq])
  exact Finmap.mem_of_lookup_eq_some rd

theorem frame_mask (a : Rows x root h) (mask : Compressed x h g) (sep : h.Disjoint f) :
    Compressed x (h ∪ f) (g ∪ f) := by
  apply mask.merge
  refine ⟨fun i => ?_⟩
  cases rd : f.lookup i with
  | none => rfl
  | some row =>
    have off : ¬Deep x i :=
      fun m => sep i (local_mark a m) (Finmap.mem_of_lookup_eq_some rd)
    rw [Option.map_some,compress_keep off]

theorem lift_mask {A : TieBookWrapper.Data} {ps : List Point} {w : Word}
    (a : Rows x root h) (mask : Compressed x h g)
    {before after : Heap} (ret : Returned A before h f w ps)
    (done : Compressed x before after) : Returned A after g f w ps := by
  obtain ⟨b,eq,ab,hf,tape⟩ := ret.parts
  obtain ⟨split,bf⟩ := (show Split before b (h ∪ f) from ⟨eq,ab⟩).swap hf
  have dis : g.Disjoint (b ∪ f) := fun i mi => split.sep i (mask.mem.mp mi)
  have next : Split after g (b ∪ f) := by
    rw [split.eq] at done
    exact ⟨done.unique (frame_mask a mask split.sep),dis⟩
  obtain ⟨finish,last⟩ := next.swap bf
  exact ⟨b,finish.eq,finish.sep,last,tape⟩

theorem amount_volume (lay : HistoricalLayout x root I K u h) :
    amount x + 1 ≤ 180 * volume I := by
  have lo : 1 ≤ volume I := by unfold volume;omega
  have := lay.logical.size
  unfold amount
  omega

theorem amount_keys (lay : HistoricalLayout x root I K u h) :
    amount x + 1 ≤ 20 * (1 + h.keys.card) := by
  obtain ⟨_,_,_,live,ov⟩ := lay.physical
  have bound := schedule_bound live
  rw [ov.keys]
  simp only [schedule,jobs,List.length_map,List.length_append,List.length_nil] at bound
  unfold amount Data.all
  rw [List.length_append]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
