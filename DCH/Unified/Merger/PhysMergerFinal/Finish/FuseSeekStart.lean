module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekPair
import Mathlib.Tactic

/-! Exclude empty intervals and handle overlapping endpoint guards. -/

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

def clearPair : Micro := .seq (.clear 0) (.clear 1)
def zero := lift (clearPair.toRoutine 8)
def check := branch 0 15 zero (branch 1 15 zero checkX)
def begin_ := seq (lift pair) (seq (lift ((Step.clear 15 : Micro).toRoutine 8)) check)

def token (v : Option Loc) := optPtr (v.map Loc.addr)

def accept : Option Loc → Option Loc → Prop
  | some l, some r => cmp l.point r.point ≠ .gt
  | _,_ => False

variable {ll rr : Option Loc}

theorem checked (lo : s.reg 0 = token ll) (hi : s.reg 1 = token rr)
    (lc : ∀ v ∈ ll, Cached s.heap v) (rc : ∀ v ∈ rr, Cached s.heap v)
    (z : s.reg 15 = .nil) :
    ∃ t, Run check s t (predClock polyCmpX + 35) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = (if accept ll rr then token ll else .nil) ∧
      t.reg 1 = (if accept ll rr then token rr else .nil) ∧ t.reg 2 = s.reg 2 := by
  let u := (s.put 0 .nil).put 1 .nil
  have go : Run zero s u 4 s.size := bank ((Step.sound _ _ (show clearPair.exec s = some u from
    rfl)).1.mono (by decide) le_rfl)
  have q : s.reg 0 = s.reg 15 ↔ ll.isNone = true := by cases ll <;> simp [lo,z,token,optPtr]
  have r' : s.reg 1 = s.reg 15 ↔ rr.isNone = true := by cases rr <;> simp [hi,z,token,optPtr]
  cases ll with
  | none =>
    have exec := cond (p:=zero) (q:=branch 1 15 zero checkX) (b:=true) q go
    exact ⟨_,exec.mono (by omega) (by omega),rfl,by simp [accept];rfl,by simp [accept];rfl,rfl⟩
  | some l =>
    cases rr with
    | none =>
      have after_ := cond (p:=zero) (q:=checkX) (b:=true) r' go
      have exec := cond (p:=zero) (q:=branch 1 15 zero checkX) (b:=false) q after_
      exact ⟨_,exec.mono (by omega) (by omega),rfl,by simp [accept];rfl,by simp [accept];rfl,rfl⟩
    | some r =>
      obtain ⟨t,run,k,c,d,g⟩ := checkX_runs (lc _ rfl) (rc _ rfl) lo hi
      have after_ := cond (p:=zero) (q:=checkX) (b:=false) r' run
      have exec := cond (p:=zero) (q:=branch 1 15 zero checkX) (b:=false) q after_
      exact ⟨_,exec.mono (by omega) (by omega),k,by by_cases e : cmp l.point r.point = .gt <;> simp [c,accept,token,optPtr,e],
        by by_cases e : cmp l.point r.point = .gt <;> simp [d,accept,token,optPtr,e],g⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
