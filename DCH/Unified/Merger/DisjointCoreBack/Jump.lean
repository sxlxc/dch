module
public import DCH.Unified.Merger.DisjointCoreFront.Rewire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront TaggedBridgeSearch PointerBridgeSearch

structure Arc where
  lane : Bool
  src : ℕ
  dst : ℕ

def Arc.Valid (x : Data) (d : Bool) (a : Arc) :=
  a.src < (path x a.lane).length ∧ a.dst < (path x a.lane).length ∧
    (if d then a.src ≤ a.dst else a.dst ≤ a.src)

def Arc.set (a : Arc) (d : Bool) (j : Bypasses) : Bypasses :=
  if a.src = a.dst then j else
    Function.update j a.lane (setBypass (j a.lane) a.src d (some a.dst))

structure Tracks (x : Data) (j : Bypasses) (h : Heap) : Prop where
  lane : ∀ b, Index x b (j b) h
  apart : ∀ b c, b ≠ c → List.Disjoint (nodes x b) (nodes x c)

def Away (x : Data) (i : ℕ) := ∀ b, i ∉ nodes x b
variable {x : Data} {j : Bypasses} {h g : Heap} {a : Arc} {d : Bool}

theorem Tracks.move (t : Tracks x j h)
    (frame : ∀ b, ∀ i ∈ nodes x b, g.lookup i = h.lookup i) : Tracks x j g :=
  ⟨fun b => ⟨(t.lane b).toLayout,fun _ hi =>
    (frame _ _ (node_mem hi)).trans ((t.lane b).nodeRow _ hi)⟩,t.apart⟩

def jump {R : ℕ} (d : Bool) (src dst : Fin R) : Routine R 10 :=
  ifEq src dst (.skip _ _) (rWrite src (bypassField d) dst)

/-- A zero-length source arc is omitted. The layout requires strict direction. -/
theorem jump_runs {R : ℕ} {s : Store R 10} (t : Tracks x j s.heap) (ok : a.Valid x d)
    {src dst : Fin R} (l : s.reg src = .ptr (addr x a.lane a.src))
    (r : s.reg dst = .ptr (addr x a.lane a.dst)) :
    ∃ u, (jump d src dst).Runs s u 2 s.size ∧ u.reg = s.reg ∧ u.heap.keys = s.heap.keys ∧
      Tracks x (a.set d j) u.heap ∧ ∀ i, Away x i → u.heap.lookup i = s.heap.lookup i := by
  obtain ⟨lo,hi,order⟩ := ok
  by_cases eq : a.src = a.dst
  · have same : s.reg src = s.reg dst := by rw [l,r,eq]
    exact ⟨s,(ifEq_true same (Routine.skip_runs s)).mono (by decide) (max_le le_rfl le_rfl),
      rfl,rfl,by rw [Arc.set,ite_eq_left eq];exact t,fun _ _ => rfl⟩
  have ne : s.reg src ≠ s.reg dst := fun e => eq ((t.lane a.lane).injective _ lo _ hi
    (Word.ptr.inj (l.symm.trans (e.trans r))))
  have legal : ∀ k, some a.dst = some k → k < (path x a.lane).length ∧
      (if d then a.src < k else k < a.src) := by
    rintro _ ⟨⟩
    exact ⟨hi,by split_ifs at * <;> omega⟩
  obtain ⟨u,go,regs,keys,new,frame⟩ := ptrChainTagged_set_bypass_runs (t.lane a.lane)
    lo d (some a.dst) legal src dst l r
  refine ⟨u,(ifEq_false ne go).mono le_rfl (max_le le_rfl le_rfl),regs,keys,⟨?_,t.apart⟩,
    fun i m => frame i (fun e => m _ (e.symm ▸ node_mem lo))⟩
  intro b
  rw [Arc.set,ite_eq_right eq]
  by_cases side : b = a.lane
  · subst b;rw [Function.update_self];exact new
  rw [Function.update_of_ne side]
  refine ⟨(t.lane b).toLayout,fun i n => (frame _ ?_).trans ((t.lane b).nodeRow i n)⟩
  exact fun e => t.apart b a.lane side (node_mem n) (e.symm ▸ node_mem lo)

def Owned (x : Data) (j : Bypasses) := ({x with jump := j} : Data).Bypasses

def Witness (x : Data) (d : Bool) (a : Arc) : Prop :=
  ∃ s ∈ x.both, ∃ o ∈ s.owner, o.left.side ≠ o.right.side ∧
    (∃ pre post, x.hull = pre ++ o.left :: o.right :: post) ∧
    x.discoverable a.lane (o.dst d) s ∧ (x.lane a.lane)[a.src]? = some (o.src d) ∧
    (x.lane a.lane)[a.dst]? = some (o.dst d)

theorem Owned.set (old : Owned x j) (w : Witness x d a) : Owned x (a.set d j) := by
  intro b i e k hit
  change a.set d j b i e = some k at hit
  unfold Arc.set at hit
  split at hit
  · exact old _ _ _ _ hit
  by_cases side : b = a.lane
  · subst b
    rw [Function.update_self,setBypass] at hit
    split at hit
    · next h =>
        obtain ⟨rfl,rfl⟩ := h
        cases hit
        exact w
    exact old _ _ _ _ hit
  rw [Function.update_of_ne side] at hit
  exact old _ _ _ _ hit

end DCH.Unified.Merger.DisjointCoreBack
