module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenClaims
import Mathlib.Tactic

/-! Normalize and publish the stack produced by either kind of wing replacement. -/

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

variable {ls le lm rs re rm : List SiteData}

variable {M : ℕ} {old : List ℕ}
structure Produced (h : Heap) (old : List ℕ) (zs ys : List SiteData)
    (k : ℕ) (u : Store M 10) (pin : Fin R_tp ↪ Fin M) : Prop where
  swap : Swap h u.heap old (ys.flatMap SiteData.ids)
  ready : Stored u.heap ys
  head : u.reg (pin (DisjointCoreTwoPhase.port 0)) = beginAt ys
  tail : u.reg (pin (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 3))) = endAt ys
  table : List.Forall₂ Normal.Change zs ys
  fee : k + archiveReserve ys ≤ archiveReserve zs + (Normal.unitPrice + 15) * zs.length + 12

def attach (code : Routine M 10) (pin : Fin R_tp ↪ Fin M) : Routine M 10 :=
  .seq (pin (DisjointCoreTwoPhase.port 27)) code (RegisterMap.program format pin)

theorem attach_runs {s t : Store M 10} {n peak : ℕ} {code : Routine M 10}
    (pin : Fin R_tp ↪ Fin M) (call : code.Runs s t n peak)
    (head : t.reg (pin (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 3))) = hd zs.reverse)
    (nil_ : t.reg (pin (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 9))) = .nil)
    (swap : Swap s.heap t.heap old (zs.flatMap SiteData.ids))
    (stack : StackRows t.heap zs.reverse) (clean : ∀ z ∈ zs, Clean t.heap z) :
    ∃ u ys k, (attach code pin).Runs s u (n+1+k) (max peak (t.size + Normal.room zs.reverse)) ∧
      Produced s.heap old zs ys k u pin ∧ ∀ i, (∀ j, pin j ≠ i) → u.reg i = t.reg i := by
  obtain ⟨base,begin_,end_⟩ := swap
  obtain ⟨v,ws,k,go,res⟩ :=
    format_runs (v:=RegisterMap.gather pin t) head nil_ end_ stack clean

  have run := RegisterMap.runs _ pin t.reg go
  rw [RegisterMap.store_gather] at run
  exact ⟨_,_,_,Routine.seq_runs _ call run,
    ⟨⟨base,begin_,res.region⟩,res.ready,(RegisterMap.inside ..).trans res.head,
      (RegisterMap.inside pin t.reg v.reg (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg 3))).trans res.tail,res.table,res.fee⟩,
    fun _ e => RegisterMap.outside _ _ _ e⟩

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
