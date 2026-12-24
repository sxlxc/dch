module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekBound
import Mathlib.Tactic

/-! A marked exit on a retained cut skips the cut's guard exactly when the guard is itself the original tip. -/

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


variable {east : Bool} {out : Word}

def skip (east : Bool) : Micro := .seqList [
  .read 6 (pointField east) 5,
  .read 8 0 9,.read 5 0 10,.read 8 1 11,.read 5 1 12,.read 8 2 13,.read 5 2 14,
  .ifEq 9 10 (.ifEq 11 12 (.ifEq 13 14 (.read 0 (along east) 0) .skip) .skip) .skip]

structure Routed (h : Heap) (east : Bool) (i : ℕ) (v : Loc) (out : Word) : Prop where
  test : ∃ j p, Slot h i (pointField east) (.ptr j) ∧ TaggedPointRow h j p ∧
    TaggedPointRow h v.cache v.point ∧
    (v.point = p → Slot h v.addr (along east) out) ∧ (v.point ≠ p → out = .ptr v.addr)

theorem skip_runs (a : Routed s.heap east i v out)
    (cur : s.reg 0 = .ptr v.addr) (rte : s.reg 6 = .ptr i) (cache : s.reg 8 = .ptr v.cache) :
    ∃ t, ((skip east).toRoutine 8).Runs s t 22 s.size ∧ Holds s t ∧ t.reg 0 = out := by
  obtain ⟨j,p,⟨_,lk,g⟩,⟨b,hb,X,Y,Z⟩,⟨q,hq,x,y,z⟩,yes,no⟩ := a.test
  let u := ((((((s.put 5 (.ptr j)).put 9 (q 0)).put 10
    (b 0)).put 11 (q 1)).put 12 (b 1)).put 13 (q 2)).put 14 (b 2)
  have eq : v.point = p ↔ q 0 = b 0 ∧ q 1 = b 1 ∧ q 2 = b 2 := by
    simp only [x,y,z,X,Y,Z,Word.scalar.injEq,Nat.cast_inj]
    constructor
    · intro e;rw [e];simp
    rintro ⟨l,r,t⟩
    have pt := Prod.ext l r
    have tag := Tag.code_injective t
    generalize v.point = m at pt tag ⊢
    cases m;cases p;simp_all only
  have cost : (skip east).cost ≤ 22 := by cases east <;> decide
  by_cases match_ : v.point = p
  · obtain ⟨_,rd,nxt⟩ := yes match_
    obtain ⟨a,b',c⟩ := eq.mp match_
    have act : (skip east).exec s = some (u.put 0 out) := by
      simp +decide [skip,u,Step.seqList,Step.exec,Store.put,cur,rte,cache,lk,g,hb,hq,a,b',c,rd,nxt]
    exact ⟨_,(Step.sound _ _ act).1.mono cost le_rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  have act : (skip east).exec s = some u := by
    simp +decide [skip,u,Step.seqList,Step.exec,Store.put,cur,rte,cache,lk,g,hb,hq]
    exact fun a b' c => (match_ (eq.mpr ⟨a,b',c⟩)).elim
  exact ⟨_,(Step.sound _ _ act).1.mono cost le_rfl,⟨rfl,rfl,rfl,rfl⟩,cur.trans (no match_).symm⟩

def probe (east : Bool) : Code :=
  .seq 8 ((bound east).toRoutine 8) (ifEq 6 15 (.skip 16 10) ((skip east).toRoutine 8))

def Found (h : Heap) (east : Bool) (i : ℕ) (out : Word) :=
  ∃ v : Loc, Slot h v.cache 6 (.ptr v.addr) ∧
    ((Load h east i v .nil ∧ out = .ptr v.addr) ∨
    ∃ k, Load h east i v (.ptr k) ∧ Routed h east k v out)

theorem probe_runs (a : Found s.heap east i out) (cur : s.reg 0 = .ptr i) :
    ∃ t, (probe east).Runs s t 42 s.size ∧ Holds s t ∧ t.reg 0 = out := by
  obtain ⟨v,back,⟨first_,rfl⟩|⟨k,first_,info⟩⟩ := a
  · obtain ⟨t,h,f,p,q,_,z⟩ := bound_runs first_ back cur
    have size : t.size = s.size := by rw [Store.size,f.1];rfl
    exact ⟨t,(Routine.seq_runs 8 h (ifEq_true (Q:=(skip east).toRoutine 8) (q.trans z.symm)
      (Routine.skip_runs _))).mono (by omega) (by omega),f,p⟩
  obtain ⟨t,h,f,p,q,c,z⟩ := bound_runs first_ back cur
  obtain ⟨m,h',f',p'⟩ := skip_runs (f.1.symm ▸ info) p q c
  have size : t.size = s.size := by rw [Store.size,f.1];rfl
  have neq : t.reg 6 ≠ t.reg 15 := by simp [q,z]
  exact ⟨m,(Routine.seq_runs 8 h (ifEq_false (P:=Routine.skip 16 10) neq h')).mono
    (by omega) (by omega),f.trans f',p'⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
