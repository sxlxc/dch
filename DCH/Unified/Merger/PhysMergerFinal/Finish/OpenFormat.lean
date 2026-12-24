module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFormatTurn
import Mathlib.Tactic

/-! Normalize and link the new wing sites before adjoining the unchanged middle. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

def format : DisjointCoreTwoPhase.Machine := .seq (DisjointCoreTwoPhase.port 27) (rClear (DisjointCoreTwoPhase.port 0))
  (.seq (DisjointCoreTwoPhase.port 27) (Normal.batch (DisjointCoreTwoPhase.arg 3)) turn)

theorem reserve_rev (zs : List SiteData) : archiveReserve zs.reverse = archiveReserve zs := by
  simp [archiveReserve]

structure Formatted (f : Heap) (zs ys : List SiteData) (t : DisjointCoreTwoPhase.State) (n : ℕ) : Prop where
  region : Region t.heap f (ys.flatMap SiteData.ids)
  ready : Stored t.heap ys
  head : t.reg (DisjointCoreTwoPhase.port 0) = beginAt ys
  tail : DisjointCoreTwoPhase.saved t (DisjointCoreTwoPhase.arg 3) = endAt ys
  table : List.Forall₂ Normal.Change zs ys
  fee : n + archiveReserve ys ≤ archiveReserve zs + (Normal.unitPrice + 15) * zs.length + 12

theorem format_runs {v : DisjointCoreTwoPhase.State} (head : DisjointCoreTwoPhase.saved v (DisjointCoreTwoPhase.arg 3) = hd zs.reverse)
    (nil_ : DisjointCoreTwoPhase.saved v (DisjointCoreTwoPhase.arg 9) = .nil)
    (reg : Region v.heap f (zs.flatMap SiteData.ids))
    (stack : StackRows v.heap zs.reverse) (clean : ∀ z ∈ zs, Clean v.heap z) :
    ∃ t ys n, format.Runs v t n (v.size + Normal.room zs.reverse) ∧
      Formatted f zs ys t n := by
  let u := v.put (DisjointCoreTwoPhase.port 0) .nil
  have bank : DisjointCoreTwoPhase.saved u = DisjointCoreTwoPhase.saved v := by funext k;simp [reg_saved,u,Store.put,DisjointCoreTwoPhase.apart]
  have top : DisjointCoreTwoPhase.saved u (DisjointCoreTwoPhase.arg 3) = SpineCore.Init.ptr zs.reverse := by
    rw [bank,head]
    rfl
  obtain ⟨a,ws,k,go,region,rows,valid,zero,keep,change,_,bound⟩ :=
    Normal.batch_runs top (by simp [u,Store.put]) (by rw [bank,nil_])
      (reg.perm (perm _).symm) stack (by simpa [u,Store.put] using clean)

  have ptr : DisjointCoreTwoPhase.saved a (DisjointCoreTwoPhase.arg 3) = hd ws.reverse.reverse := by
    rw [keep,top,List.reverse_reverse]
    change front _ = front (ws.map SiteData.addr)
    rw [Normal.addresses change]
  obtain ⟨t,finish,local_,ready,first,last⟩ := turn_runs ptr zero (by rw [keep,bank,nil_])
    (region.perm (perm _).symm) (by rwa [List.reverse_reverse]) (by simpa using valid)
  have same : List.Forall₂ Normal.Change zs ws.reverse := by
    simpa only [List.reverse_reverse] using List.forall₂_reverse_iff.mpr change
  refine ⟨t,ws.reverse,_,(Routine.seq_runs (DisjointCoreTwoPhase.port 27) (rClear_runs v (DisjointCoreTwoPhase.port 0))
    (Routine.seq_runs (DisjointCoreTwoPhase.port 27) go finish)).mono le_rfl
      (max_le (Nat.le_add_right ..) (max_le le_rfl go.output_size)),local_,ready,first,last,same,?_⟩
  rw [reserve_rev,List.length_reverse] at bound
  rw [reserve_rev,List.length_reverse,Nat.add_mul]
  have := change.length_eq
  rw [List.length_reverse] at this
  omega

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
