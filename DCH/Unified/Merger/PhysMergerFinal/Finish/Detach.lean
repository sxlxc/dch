module
public import DCH.Unified.Merger.DisjointCoreBack.HullRun
import Mathlib.Tactic

/-! Clear both obsolete hull links on the demoted pivot. The point remains on its own lane and all lower fields stay intact. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Hull (Field)
variable {x : Data} {jump : Bypasses} {s : Store 8 10} {h f g : Heap} {i n : ℕ}
  {flip : Bool} {r : Row}

def detached (flip : Bool) (i : ℕ) (h : Heap) :=
  if flip then updField (updField h (some i) 8 .nil) (some i) 9 .nil else h

def detach (flip : Bool) : Routine 8 10 :=
  if flip then .seq 1 (rWrite 0 8 1) (rWrite 0 9 1) else .skip _ _

theorem detach_runs (cur : flip = true → s.reg 0 = .ptr i) (zero : s.reg 1 = .nil)
    (live : flip = true → i ∈ s.heap) :
    (detach flip).Runs s ⟨s.reg,detached flip i s.heap⟩ 3 s.size := by
  cases flip
  · exact (Routine.skip_runs s).mono (by decide) le_rfl
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (live rfl)
  let u : Store 8 10 := ⟨s.reg,updField s.heap (some i) 8 .nil⟩
  have one : (rWrite 0 8 1).Runs s u 1 s.size := by
    have run := rWrite_runs s 0 8 1 (cur rfl) lk
    rw [zero] at run
    unfold u
    rw [updField,lk]
    exact run
  have rd := updField_lookup_self 8 .nil lk
  have two : (rWrite 0 9 1).Runs u ⟨s.reg,detached true i s.heap⟩ 1 u.size := by
    have run := rWrite_runs u 0 9 1 (cur rfl) rd
    rw [show u.reg 1 = .nil from zero] at run
    change (rWrite 0 9 1).Runs u ⟨s.reg,updField u.heap (some i) 9 .nil⟩ 1 u.size
    rw [updField,show u.heap.lookup i = _ from rd]
    exact run
  exact (Routine.seq_runs 1 one two).mono le_rfl (max_le le_rfl one.output_size)

@[simp] theorem detached_keys (flip : Bool) (i : ℕ) (h : Heap) :
    (detached flip i h).keys = h.keys := by cases flip <;> simp [detached]

theorem detached_off (diff : flip = true → n ≠ i) :
    (detached flip i h).lookup n = h.lookup n := by
  cases flip
  · rfl
  have ne : some i ≠ some n := mt Option.some.inj (diff rfl).symm
  rw [detached,ite_eq_left rfl,updField_lookup_ne _ _ ne,updField_lookup_ne _ _ ne]

theorem detached_row (lk : h.lookup i = some r) :
    (detached true i h).lookup i =
      some (Function.update (Function.update r 8 .nil) 9 .nil) :=
  updField_lookup_self _ _ (updField_lookup_self _ _ lk)

theorem detached_split (sp : Split g h f) (live : flip = true → i ∈ h) :
    Split (detached flip i g) (detached flip i h) f := by
  cases flip
  · exact sp
  have first := sp.poke (n:=some i) (by rintro _ ⟨⟩;exact live rfl) 8 .nil
  exact first.poke (n:=some i) (by rintro _ ⟨⟩;rw [←Finmap.mem_keys,updField_keys,Finmap.mem_keys];exact live rfl) 9 .nil

theorem detached_frame (off : flip = true → Away x i) : Hull.Frame x h (detached flip i h) := by
  cases flip
  · exact Hull.Frame.refl _ _
  exact (Hull.high h (off rfl) 8 (by decide) .nil).trans
    (Hull.high _ (off rfl) 9 (by decide) .nil)

theorem detached_tracks (a : Tracks x jump h) (off : flip = true → Away x i) :
    Tracks x jump (detached flip i h) :=
  a.move (detached_frame off).nodes

end DCH.Unified.Merger.PhysMergerFinal.Finish
