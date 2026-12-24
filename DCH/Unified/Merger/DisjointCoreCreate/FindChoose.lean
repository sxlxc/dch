module
public import DCH.Unified.Merger.DisjointCoreCreate.FindAttach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge Archive
open TieBookWrapper (bit)
namespace Find

def flag : Step 51 10 := .seq (.read 14 4 11) (.const 1 12)
def choose : Routine 51 10 := .seq 8 (flag.toRoutine 8) (ifEq 11 12 (pushOwner true) (pushOwner false))

variable {x : Data} {s : Frame} {p q a u v b : Loc} {f : Heap} {ss : List SiteData}

theorem side_row {h : Heap} (ls : ∀ b, Lane x h b) (m : p ∈ x.all) :
    ∃ r, h.lookup p.addr = some r ∧ r 4 = bit p.side := by
  have get {d} (n : p ∈ x.lane d) : ∃ r, h.lookup p.addr = some r ∧ r 4 = bit p.side := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
    obtain ⟨_,_,_,_,_,_,lk⟩ := (ls d).cells _ hi
    exact ⟨_,lk,rfl⟩
  exact (List.mem_append.mp m).elim (get (d:=false)) (get (d:=true))

theorem choose_runs (ls : ∀ b, Lane x s.heap b) (inc : x.hull ⊆ x.all)
    (pt : Partner x p q a u v b) (cur : ChainAt f s.heap (s.reg (lane p.side)) ss)
    (P : s.reg 14 = .ptr p.addr) (Q : s.reg 10 = .ptr q.addr)
    (A : s.reg 23 = .ptr a.addr) (U : s.reg 25 = .ptr u.addr)
    (V : s.reg 24 = .ptr v.addr) (B : s.reg 26 = .ptr b.addr) :
    ∃ t, choose.Runs s t 149 (s.size+6) ∧ Pushed x p q f s.heap t.heap (t.reg (lane p.side)) ss ∧
      ∀ i : Fin 51, i.val < 11 → i ≠ lane p.side → t.reg i = s.reg i := by
  obtain ⟨r,h,e⟩ := side_row ls (inc (mixed_mem pt.mixed).1)
  let y := (s.put 11 (bit p.side)).put 12 (.scalar 1)
  have one : (flag.toRoutine 8).Runs s y 3 s.size := (Step.sound _ _
    (by simp +decide [flag,Step.exec,y,Store.put,P,h,e])).1
  have hold (i : Fin 51) (le : i.val < 11) : y.reg i = s.reg i := by
    simp only [y,Store.put,Function.update_apply];split_ifs <;> first | rfl | omega
  have src : ChainAt f y.heap (y.reg (lane p.side)) ss := by
    rw [hold _ (by cases p.side <;> decide)];exact cur
  obtain ⟨t,go,out,keep⟩ := push_runs (s:=y) ls inc pt src P Q A U V B
  have br : (Comparison.equal 11 12).target y = some p.side := by
    cases eq : p.side <;> simp +decide [Comparison.target,y,Store.put,eq,bit]
  have go' : (if p.side then pushOwner true else pushOwner false).Runs y t 144 (s.size+6) := by
    rw [show (if p.side then pushOwner true else pushOwner false) = pushOwner p.side by cases p.side <;> rfl]
    exact go
  refine ⟨_,(Routine.seq_runs 8 one (Routine.branch_runs (P:=pushOwner true) (Q:=pushOwner false)
    br go')).mono le_rfl ?_,out,fun i hi ne => (keep i hi ne).trans (hold i hi)⟩
  change max s.size (max s.size (s.size+6)) ≤ _;omega

end Find
end DCH.Unified.Merger.DisjointCoreCreate
