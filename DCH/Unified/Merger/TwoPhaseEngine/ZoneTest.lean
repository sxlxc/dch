module
public import DCH.Unified.Merger.TwoPhaseEngine.ZoneCompare
public import DCH.Unified.Merger.TwoPhaseEngine.Zones
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay SymbolicApply FingerTree24Mut
namespace Zone
variable {s : State} {q : Exact.Query} {v : Loc} {h : Heap}
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {lo hi : Loc} {wall : Bool} {τ : Params} {z : Point}

def classify (wall : Bool) : Machine := .seq (port 27) (test true wall 12)
  (ifEq (port 14) (high 15) (test false wall 13) (.skip _ _))

def fee (wall : Bool) := cost true wall + cost false wall + 2

def Outside (lo hi : Loc) (τ : Params) (z : Point) :=
  z.1 ≤ (lo.eval τ).1 ∨ (hi.eval τ).1 ≤ z.1

structure Loaded (s : State) (h : Heap) (q : Exact.Query) (lo hi : Loc) : Prop where
  west : bankRegs s 12 = .ptr lo.cache
  east : bankRegs s 13 = .ptr hi.cache
  zero : bankRegs s 15 = .nil
  left : TaggedPointRow h lo.cache lo.point
  right : TaggedPointRow h hi.cache hi.point
  args : q.loaded s
  ready : q.ready h

theorem classify_runs (a : Loaded s h q lo hi) (sub : CertRefine.Seed.Contains h s.heap)
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (l : Exact.XSign wall q τ lo) (r : Exact.XSign wall q τ hi) :
    ∃ t, (classify wall).Runs s t (fee wall) s.size ∧ Keeps s t ∧
      ((low t).reg 14 ≠ .nil ↔ Outside lo hi τ z) := by
  obtain ⟨u,go,ku,bit⟩ := test_runs true wall 12 a.west a.left a.args a.ready sub
  have west : compare true wall q lo = true ↔ z.1 ≤ (lo.eval τ).1 := compare_iff geo l
  have east : compare false wall q hi = true ↔ (hi.eval τ).1 ≤ z.1 := compare_iff geo r
  have nil : u.reg (high 15) = .nil := (congrFun ku.bank 15).trans a.zero
  have size : u.size = s.size := congrArg (fun g : Heap => g.keys.card) ku.heap
  by_cases left : compare true wall q lo = true
  · rw [left] at bit
    have ne : u.reg (port 14) ≠ u.reg (high 15) := by
      rw [nil,←Fusion.reg_low,bit];simp [Shadow.bit]
    have branch := ifEq_false (P:=test false wall 13) ne (Routine.skip_runs u)
    refine ⟨_,(Routine.seq_runs (port 27) go branch).mono (by unfold fee;omega)
      (by simp [size]),ku,?_⟩
    simp [bit,Shadow.bit,Outside,west.mp left]
  have miss := mt west.mpr left
  have eq : u.reg (port 14) = u.reg (high 15) := by
    rw [nil,←Fusion.reg_low,bit];simp [Shadow.bit,left]
  obtain ⟨t,call,kt,result⟩ := test_runs false wall 13 ((congrFun ku.bank 13).trans a.east)
    a.right (Exact.Query.keep a.args ku.bank) a.ready (by rw [ku.heap];exact sub)
  have branch := ifEq_true (Q:=.skip _ _) eq call
  refine ⟨_,(Routine.seq_runs (port 27) go branch).mono (by unfold fee;omega)
    (by simp [size]),⟨kt.heap.trans ku.heap,kt.bank.trans ku.bank,kt.root.trans ku.root,
      fun j jh jn => (kt.upper j jh jn).trans (ku.upper j jh jn)⟩,?_⟩
  simp [result,Outside,miss,←east,Shadow.bit]

theorem Keeps.tree {t : State} (k : Keeps s t) {vs phi o} (p : Padded s vs phi o) :
    Padded t vs phi o := by
  rw [Padded,k.root,k.upper 24 (by decide) (by decide),k.upper 25 (by decide) (by decide),k.bank]
  exact p

end Zone

end DCH.Unified.Merger.TwoPhaseEngine
