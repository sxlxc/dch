module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekStart
import Mathlib.Tactic

/-! Physical acquisition of checked run endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


open MergerInit.Machine (lift bank Run seq branch cond)
open CertRefine.PerturbBridge (cmp)
variable {ll rr : Option Loc}

theorem begin_runs (a : Found s.heap true i (token ll)) (b : Found s.heap false j (token rr))
    (p : s.reg 0 = .ptr j) (q : s.reg 1 = .ptr i)
    (lc : ∀ v ∈ ll, Cached s.heap v) (rc : ∀ v ∈ rr, Cached s.heap v) :
    ∃ t, Run begin_ s t (predClock polyCmpX + 130) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = (if accept ll rr then token ll else .nil) ∧
      t.reg 1 = (if accept ll rr then token rr else .nil) ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨t,r,h,l,k,e⟩ := pair_runs a b p q
  let u := t.put 15 .nil
  have eq : u.heap = s.heap := h
  have sz : t.size = s.size := by rw [Store.size,h];rfl
  have step : ((Step.clear 15 : Micro).toRoutine 8).Runs t u 1 t.size :=
    (Step.sound _ _ (by rfl)).1
  obtain ⟨v,run,h',pl,pr,g⟩ :=
    checked (s:=u) (ll:=ll) (rr:=rr) l k (eq.symm ▸ lc) (eq.symm ▸ rc) rfl
  have size : u.size = t.size := rfl
  exact ⟨_,((bank r).then ((bank step).then run)).mono (by omega) (by omega),
    h'.trans eq,pl,pr,g.trans e⟩


end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
