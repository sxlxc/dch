module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecResolve
import Mathlib.Tactic

/-! Lift disconnection to the logical graph while retaining the exact physical scalar mask. -/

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

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing
variable {final done_ : Heap} {ws : Port → Word}
  (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)

private theorem materialize (is : Finset ℕ) (row : ℕ → Row) :
    ∃ h : Heap, ∀ i, h.lookup i = if i ∈ is then some (row i) else none := by
  induction is using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert j is _ ih =>
    obtain ⟨h,look⟩ := ih
    refine ⟨h.insert j (row j),fun i => ?_⟩
    by_cases eq : i = j
    · subst i;simp
    simp [Finmap.lookup_insert_of_ne _ eq,look,eq]

theorem blank_logical {mask : Crossing.Masked}
    (before : Compressed x h g) (after : Blanked g f mask)
    (ok : ∀ i, ¬mask i 7) :
    ∃ k, Compressed x k f ∧ Blanked h k mask := by
  let row (i : ℕ) (j : Fin 10) := if mask i j then Word.nil else (h.lookup i).getD (fun _ => .nil) j
  obtain ⟨k,look⟩ := materialize h.keys row
  have keys : k.keys = h.keys := by
    ext i
    rw [Finmap.mem_keys,Finmap.mem_iff,look]
    split <;> simp [*]
  refine ⟨k,⟨?_⟩,keys,?_⟩
  · intro i
    rw [look]
    split
    next m =>
      obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
      obtain ⟨q,lk,fields⟩ := after.read _ _ (before.read rd)
      rw [lk,Option.map_some]
      apply congrArg some
      funext j
      rw [fields]
      by_cases eq : j = 7
      · subst j
        by_cases hit : Deep x i <;> simp [ok,row,rd,compress,hit]
      rw [compress_other eq,compress_other eq]
      simp [row,rd]
    next m =>
      rw [Finmap.lookup_eq_none.mpr (show i ∉ f by
        rw [←Finmap.mem_keys,after.keys,before.keys];exact m)]
      rfl
  intro i r rd
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  refine ⟨row i,by rw [look,ite_eq_left mem],?_⟩
  simp [row,rd]

include w
theorem Linked.restore (mask : Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final)
    (bl : Blanked final done_ (damageMask x a.pivot false tab ws))
    (tag : ∀ d, ∃ j, Tagged done_ (y.lane d) j) :
    ∃ logical, Compressed y logical done_ ∧
      Blanked (laneHeap a (tab a.pivot) h patch lo hi e) logical (damageMask x a.pivot false tab ws) ∧
      (∀ d, FullLanes logical d (y.lane d)) ∧
      ∀ d, ∀ v ∈ y.lane d, logical.lookup v.node = done_.lookup v.node := by
  obtain ⟨_,_,live,_⟩ := w.graph
  have ok : ∀ i, ¬damageMask x a.pivot false tab ws i 7 := by
    intro i hit
    obtain ⟨_,_,⟨_,eq⟩|⟨_,lt⟩⟩ := reaches live.graph hit
    · exact (by decide : ¬((7 : Fin 10) = 5 ∨ (7 : Fin 10) = 6)) eq
    exact (by decide : ¬(7 : Fin 10).val < 4) lt
  obtain ⟨logical,packed,clear⟩ := blank_logical mask bl ok
  refine ⟨logical,packed,clear,?_,fun _ _ mv => (packed.keep (w.node (w.source mv)).1).symm⟩
  intro d
  obtain ⟨_,chain⟩ := tag d
  have rows := w.rows d chain.nd
  refine ⟨rows.unique,?_⟩
  intro i lt
  have mem := List.getElem_mem (l:=y.lane d) lt
  obtain ⟨side,virt,cells,cache⟩ := rows.cells i lt
  refine ⟨side,virt,?_,?_⟩
  · rw [(w.unwritten mem clear).1];exact cells
  rw [(w.unwritten mem clear).2];exact cache

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
