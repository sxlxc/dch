module

public import DCH.Unified.Merger.MergerInit.Candidates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep

open Machine Ray

inductive Chain (h : Rows 10) : Word → List TaggedPoint → Prop
  | nil : Chain h .nil []
  | cons {i r p ps} (lk : h.lookup i = some r) (pt : TaggedPointRow h i p)
      (tail : Chain h (r 4) ps) : Chain h (.ptr i) (p::ps)

def Maybe (h : Rows 10) (w : Word) : Option TaggedPoint → Prop
  | none => w = .nil
  | some p => point h w p

variable {h f : Rows 10} {w : Word} {ps : List TaggedPoint} {p : TaggedPoint}

theorem Chain.cursor (a : Renew.Cursor h w ps) : Chain h w ps := by
  obtain ⟨xs,path,pts,rfl⟩ := a.points
  clear a
  induction xs generalizing w with
  | nil => change w = .nil at path;rw [path];exact .nil
  | cons x xs ih =>
    obtain ⟨rfl,v,lk,tail⟩ := path
    exact .cons lk (pts _ List.mem_cons_self) (ih tail (fun _ m => pts _ (.tail _ m)))

theorem Chain.mono (a : Chain h w ps) (inc : HeapSub h f) : Chain f w ps := by
  induction a with
  | nil => exact .nil
  | cons l pt _ ih =>
    obtain ⟨r,rd,e⟩ := pt
    exact .cons (inc _ _ l) ⟨r,inc _ _ rd,e⟩ ih

theorem Chain.head (a : Chain h w ps) : Maybe h w ps.head? := by
  cases a with
  | nil => rfl
  | cons _ pt _ => exact ⟨_,rfl,pt⟩

theorem Chain.peek (a : Chain h w (p::ps)) :
    ∃ i r, w = .ptr i ∧ h.lookup i = some r ∧ point h w p ∧ Chain h (r 4) ps := by
  cases a with | cons l pt b => exact ⟨_,_,rfl,l,⟨_,rfl,pt⟩,b⟩

theorem Maybe.mono {o} (a : Maybe h w o) (inc : HeapSub h f) : Maybe f w o := by
  cases o
  · exact a
  exact point.mono a inc

structure Ports where
  prev : R
  cur : R
  lo : 3 ≤ prev
  hi : prev ≤ 7
  next : cur.val = prev.val + 1

def mid : Ports := ⟨3,4,by decide,by decide,rfl⟩
def left : Ports := ⟨5,6,by decide,by decide,rfl⟩
def right : Ports := ⟨7,8,by decide,by decide,rfl⟩

structure At (f : Rows 10) (b : Ports) (s : Mem) (c : Slider) : Prop where
  prev : Maybe f (s.reg b.prev) c.back.head?
  cur : Chain f (s.reg b.cur) c.front

structure Saved (b : Ports) (s t : Mem) : Prop where
  heap : t.heap = s.heap
  reg : ∀ i : R, i ≠ b.prev → i ≠ b.cur → i ≠ 12 → i ≠ 13 → t.reg i = s.reg i

structure Fixed (s t : Mem) : Prop where
  heap : t.heap = s.heap
  reg : ∀ i : R, i ≠ 12 → i ≠ 13 → t.reg i = s.reg i

structure Context (s : Mem) : Prop where
  nil : s.reg 15 = .nil
  lt : s.reg 14 = value .lt

def checkCost := predClock polyOrient + predClock polyCmpX + 45

def Check (b : Ports) (test : TaggedPoint → Bool) (code : Code) (s : Mem) :=
  ∀ u : Mem, u.heap = s.heap → (∀ i : R, i ≤ 2 → u.reg i = s.reg i) → Context u →
    ∀ q, point u.heap (u.reg b.cur) q →
      ∃ v, Run code u v checkCost u.size ∧ Fixed u v ∧
        (v.reg 13 = v.reg 14 ↔ test q)

def move (b : Ports) : Step 16 10 :=
  .seqList [.copy b.cur b.prev,.read b.cur 4 b.cur,.copy b.cur 13]

def tick (b : Ports) (check : Code) : Code :=
  seq check (branch 13 14 (lift ((move b).toRoutine 15)) (lift (rClear 13)))

def scan (b : Ports) (check : Code) := seq (lift (rCopy b.cur 13)) (loop 13 15 (tick b check))

variable {b : Ports} {s u v : Mem}

theorem Saved.trans (a : Saved b s u) (z : Saved b u v) : Saved b s v :=
  ⟨z.heap.trans a.heap,fun _ j k l m => (z.reg _ j k l m).trans (a.reg _ j k l m)⟩

theorem Fixed.saved (b : Ports) (a : Fixed s u) : Saved b s u :=
  ⟨a.heap,fun _ _ _ => a.reg _⟩

theorem Saved.ctx (a : Saved b s u) (c : Context s) : Context u := by
  have hi : b.prev.val ≤ 7 := b.hi
  have n := b.next
  exact ⟨(a.reg 15 (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by decide) (by decide)).trans c.nil,
    (a.reg 14 (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by decide) (by decide)).trans c.lt⟩

theorem Saved.low (a : Saved b s u) (i : R) (h : i ≤ 2) : u.reg i = s.reg i := by
  have lo : 3 ≤ b.prev.val := b.lo
  change i.val ≤ 2 at h
  have n := b.next
  exact a.reg _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

theorem Fixed.atPort {c : Slider} (a : Fixed s u) (cfg : At f b s c) : At f b u c := by
  have hi : b.prev.val ≤ 7 := b.hi
  have n := b.next
  constructor
  · rw [a.reg b.prev (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)];exact cfg.prev
  rw [a.reg b.cur (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)];exact cfg.cur

end Sweep
end DCH.Unified.Merger.MergerInit
