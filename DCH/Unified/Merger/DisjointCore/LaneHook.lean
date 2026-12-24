module
public import DCH.Unified.Merger.DisjointCore.LaneRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

def pair (g : Heap) (v : Loc) (p : Word) :=
  (g.insert v.cache (cacheRow v)).insert v.addr (blank v p .nil)

def hook : Micro := .seq (.ifEq 2 8 (.copy 13 3) (.write 2 1 13)) (.copy 13 2)

structure State (d : Directory) (b : Bool) (f : Heap) (vs : List Loc) (s : Mem) : Prop where
  rows : ∃ a, Split s.heap a f ∧ Back d b a .nil vs
  top : s.reg 2 = first vs
  start : s.reg 3 = first vs.reverse
  zero : s.reg 8 = .nil

def Same (s t : Mem) := t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1

theorem Same.trans {t u : Mem} (x : Same s t) (y : Same t u) : Same s u :=
  ⟨y.1.trans x.1,y.2.trans x.2⟩

theorem hook_runs {v : Loc} (parts : Split s.heap (pair a v (first vs)) f)
    (old : Back d b a .nil vs) (fr : v.cache ∉ a) (fresh : v.addr ∉ a.insert v.cache (cacheRow v))
    (side : v.side = b) (base : v.base = baseOf d v.point)
    (clean : v.incident = none ∧ v.shortcut = none)
    (top : s.reg 2 = first vs) (start : s.reg 3 = first vs.reverse)
    (zero : s.reg 8 = .nil) (new : s.reg 13 = .ptr v.addr) :
    ∃ t, (hook.toRoutine 8).Runs s t 4 s.size ∧ State d b f (v::vs) t ∧ Same s t := by
  cases old with
  | nil =>
    let t := (s.put 3 (.ptr v.addr)).put 2 (.ptr v.addr)
    have ev : hook.exec s = some t := by
      simp +decide [hook,Step.exec,top,zero,first,front,optPtr,new,t,Store.put]
    refine ⟨t,(Step.sound _ _ ev).1,⟨⟨_,parts,.add (.nil _) fr fresh side base clean⟩,?_,?_,?_⟩,?_⟩
    all_goals simp +decide [Same,t,Store.put,first,front,optPtr,zero]
  | @add g _ u us prev cf lf sd bs cl =>
    let mid := g.insert u.cache (cacheRow u)
    let r := blank u (first us) .nil
    let r' := blank u (first us) (.ptr v.addr)
    let a' := mid.insert u.addr r'
    have nc : v.cache ≠ u.addr := fun e => fr (Finmap.mem_insert.mpr (.inl e))
    have nl : v.addr ≠ u.addr := fun e =>
      fresh (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inl e))))
    have lk : s.heap.lookup u.addr = some r := parts.read (by
      unfold pair
      rw [Finmap.lookup_insert_of_ne _ nl.symm,Finmap.lookup_insert_of_ne _ nc.symm]
      exact Finmap.lookup_insert _)
    let t : Mem := ⟨(s.put 2 (.ptr v.addr)).reg,s.heap.insert u.addr r'⟩
    change s.reg 2 = .ptr u.addr at top
    have ev : hook.exec s = some t := by
      simp +decide [hook,Step.exec,top,zero,new,t,Store.put,lk,r,r',write_next]
    have mem : u.addr ∈ pair (mid.insert u.addr r) v (first (u::us)) :=
      Finmap.mem_of_lookup_eq_some (show (pair _ _ _).lookup _ = some r from by
        unfold pair
        rw [Finmap.lookup_insert_of_ne _ nl.symm,Finmap.lookup_insert_of_ne _ nc.symm]
        exact Finmap.lookup_insert _)
    have out : Split t.heap (pair a' v (first (u::us))) f := by
      have p := parts.insert (parts.sep _ mem) r'
      unfold pair at p
      rw [Finmap.insert_insert_of_ne _ nl,Finmap.insert_insert_of_ne _ nc,Finmap.insert_insert] at p
      exact p
    have cf' : v.cache ∉ a' := by simpa only [a',mid,Finmap.mem_insert] using fr
    have lf' : v.addr ∉ a'.insert v.cache (cacheRow v) := by
      simpa only [a',mid,Finmap.mem_insert] using fresh
    have ff : first (v::u::us).reverse = first (u::us).reverse := by
      simp [first,front,List.reverse_cons,List.head?_append]
    refine ⟨t,(Step.sound _ _ ev).1,⟨⟨_,out,.add (.add prev cf lf sd bs cl)
      cf' lf' side base clean⟩,?_,?_,?_⟩,?_⟩
    · rfl
    · rw [ff];simpa +decide [t,Store.put] using start
    all_goals simp +decide [Same,t,Store.put,zero]

end InitLane

end DCH.Unified.Merger.DisjointCore
