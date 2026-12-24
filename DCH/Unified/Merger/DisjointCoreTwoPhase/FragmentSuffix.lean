module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open DCH.Unified.JoinDelete Cleanup Fusion
open scoped Classical

variable {s t : State} {c : Contact} {v : Loc} {i j k n : ℕ}
    {g h f : Heap} {w : Word} {d hi : BoundRec} {S T : Finset Point} {H : Finset Shortcut}

def suffixJob (n : ℕ) (lo hi : BoundRec) : BandJob :=
  ⟨n,lo,hi,.ptr lo.vertex.addr,.ptr hi.vertex.addr⟩

def suffixRows (g : Heap) (d : BoundRec) (k n : ℕ) (w : Word) :=
  (g.insert k (boundRow (cutEnd d k))).insert n (half true d k n w)

/-- The heap below a deferred suffix can change while its residual is
processed. Only the two temporary rows and the successor must persist. -/
structure Deferred (s : State) (g : Heap) (d : BoundRec) (k n : ℕ) (w : Word) : Prop where
  cut : k ∉ g
  header : n ∉ g.insert k (boundRow (cutEnd d k))
  heap : s.heap = suffixRows g d k n w
  ptr : saved s (arg 2) = .ptr n

theorem Fragment.deferred (a : Fragment s t true c v i j k n) :
    Deferred t (endRows s.heap c true v i j) (reverseEnd c true v i j) k n (saved s (arg 8)) :=
  ⟨a.cut,a.header,a.heap,by rw [a.bank];exact Function.update_self ..⟩

theorem Deferred.finish (a : Deferred s g d k n w) (zero : saved s (arg 9) = .nil)
    (done : s.reg (port 0) = w) :
    ∃ t, commit.Runs s t 9 s.size ∧ t.reg (port 0) = w ∧
      t.heap = suffixRows g d k n (saved s (arg 3)) ∧
      saved t (arg 3) = .ptr n ∧ saved t (arg 2) = .nil ∧ saved t (arg 9) = .nil := by
  have row : s.heap.lookup n = some (half true d k n w) := by
    rw [a.heap];exact Finmap.lookup_insert _
  obtain ⟨t,go,head,hp,bank⟩ := commit_runs a.ptr zero row done
  rw [a.heap,suffixRows,Finmap.insert_insert] at hp
  refine ⟨t,go,head,hp,?_,?_,?_⟩ <;> rw [bank] <;> simp +decide [zero]

theorem Deferred.pair (a : Deferred s g d k n w) (zero : saved s (arg 9) = .nil)
    (done : s.reg (port 0) = w) (lo : g.lookup d.addr = some (boundRow d))
    (high : g.lookup hi.addr = some (boundRow hi)) :
    ∃ t, commit.Runs s t 9 s.size ∧ t.reg (port 0) = w ∧ saved t (arg 2) = .nil ∧
      saved t (arg 9) = .nil ∧ PendingRows hi t.heap (saved t (arg 3)) 0 g (saved s (arg 3))
        (some (suffixJob n d hi)) := by
  obtain ⟨t,go,head,hp,top,nil,z⟩ := a.finish zero done
  have off := a.header
  rw [Finmap.mem_insert,not_or] at off
  obtain ⟨own,part⟩ := cutSplit d (k:=k)
    (h:=g.insert n (half true d k n (saved s (arg 3)))) (by simp [(Ne.symm off.1),a.cut])
  refine ⟨t,go,head,nil,z,?_⟩
  rw [top,hp,suffixRows,Finmap.insert_insert_of_ne _ (Ne.symm off.1)]
  exact .pair (j:=suffixJob n d hi) rfl off.2 lo high own part

theorem Deferred.orphan (a : Deferred s g d k n w) (zero : saved s (arg 9) = .nil)
    (done : s.reg (port 0) = w) (own : isolated d .nil) (part : Split g (descriptor d .nil) f)
    (e : EdgeEquality S T H) (x : ℝ) :
    ∃ t, commit.Runs s t 9 s.size ∧ t.reg (port 0) = w ∧ saved t (arg 2) = .nil ∧
      saved t (arg 9) = .nil ∧ ReverseBatch t.heap (saved t (arg 3))
        [.reversed (.equality e) (.cut x)] f (saved s (arg 3)) none := by
  obtain ⟨t,go,head,hp,top,nil,z⟩ := a.finish zero done
  obtain ⟨sep,cut⟩ := appendRow part a.cut (boundRow (cutEnd d k))
  have eq : descriptor (cutEnd d k) .nil = single k (boundRow (cutEnd d k)) :=
    Finmap.empty_union
  rw [← eq] at sep cut
  obtain ⟨off,all⟩ := appendRow cut a.header (half true d k n (saved s (arg 3)))
  refine ⟨t,go,head,nil,z,?_⟩
  rw [hp,top]
  exact .orphan (j:=suffixJob n d d) (cut:=cutEnd d k) all ⟨own,(cutSplit d a.cut).1,sep,off⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
