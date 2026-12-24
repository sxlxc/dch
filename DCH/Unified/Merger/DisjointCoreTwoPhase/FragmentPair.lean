module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete Cleanup Fusion
open scoped Classical

variable {s t : State} {c : Contact} {v : Loc} {i j k n m p : ℕ}
    {g : Heap} {w : Word} {d : BoundRec} {S T : Finset Point} {H : Finset Shortcut}

private theorem underSuffix {u : ℕ} (r : TieBookWrapper.Row) (off : u ∉ suffixRows g d m p w) :
    u ∉ g ∧ (suffixRows g d m p w).insert u r = suffixRows (g.insert u r) d m p w := by
  simp only [suffixRows,Finmap.mem_insert,not_or] at off
  refine ⟨off.2.2,?_⟩
  rw [suffixRows,Finmap.insert_insert_of_ne _ (Ne.symm off.1),
    Finmap.insert_insert_of_ne _ (Ne.symm off.2.1)]
  rfl

/-- Insert the newly allocated reverse descriptor under the older header
and cut. Neither half assumes a prepared job or a preexisting high bound. -/
theorem Fragment.adjacent (a : Fragment s t false c v i j k n)
    (hp : s.heap = suffixRows g d m p w) (top : saved s (arg 3) = .ptr p)
    (cut : m ∉ g) (header : p ∉ g.insert m (boundRow (cutEnd d m)))
    (lo : g.lookup d.addr = some (boundRow d)) :
    PendingRows (reverseEnd c false v i j) (endRows s.heap c false v i j)
      (saved s (arg 3)) 0 (endRows g c false v i j) w
      (some (suffixJob p d (reverseEnd c false v i j))) := by
  have one := a.line
  have two := a.bound
  rw [hp] at one two
  obtain ⟨fi,li⟩ := underSuffix (lineRow (mirror c false v i)) one
  rw [li] at two
  obtain ⟨fj,lj⟩ := underSuffix (boundRow (reverseEnd c false v i j)) two
  have low : (endRows g c false v i j).lookup d.addr = some (boundRow d) :=
    Divide.include_insert fj _ _ _ (Divide.include_insert fi _ _ _ lo)
  have high : (endRows g c false v i j).lookup j = some (boundRow (reverseEnd c false v i j)) :=
    Finmap.lookup_insert _
  simp only [suffixRows,Finmap.mem_insert,not_or] at one two header
  have off : p ∉ endRows g c false v i j := by
    simp [endRows,Ne.symm one.1,Ne.symm two.1,header.2]
  have fresh : m ∉ endRows g c false v i j := by
    simp [endRows,Ne.symm one.2.1,Ne.symm two.2.1,cut]
  have eq : endRows s.heap c false v i j = suffixRows (endRows g c false v i j) d m p w := by
    rw [endRows,hp,li,lj];rfl
  obtain ⟨own,part⟩ := cutSplit d (k:=m)
    (h:=(endRows g c false v i j).insert p (half true d m p w)) (by simp [Ne.symm header.1,fresh])
  rw [eq,top,suffixRows,Finmap.insert_insert_of_ne _ (Ne.symm header.1)]
  exact .pair (j:=suffixJob p d (reverseEnd c false v i j)) rfl off low high own part

theorem Fragment.pack_adjacent (a : Fragment s t false c v i j k n)
    (hp : s.heap = suffixRows g d m p w) (top : saved s (arg 3) = .ptr p)
    (cut : m ∉ g) (header : p ∉ g.insert m (boundRow (cutEnd d m)))
    (lo : g.lookup d.addr = some (boundRow d)) (zero : saved t (arg 9) = .nil)
    (x y : ℝ) (e r : EdgeEquality S T H) :
    let job := suffixJob p d (reverseEnd c false v i j)
    ReverseBatch t.heap (saved t (arg 3))
      [.reversed (.cut x) (.equality r),.reversed (.equality e) (.cut y)]
      (endRows g c false v i j) w (some (e,r,job)) ∧
    ∃ u, packBody.Runs t u 768 t.size ∧ Hardware.Audited packBody t u 768 t.size ∧
      u.heap = (endRows g c false v i j).insert p (job.packed w (saved t (cell 25))) ∧
      saved u (arg 3) = w ∧ saved u (cell 25) = .ptr p := by
  have batch := a.join [] x y e r (a.adjacent hp top cut header lo)
  obtain ⟨_,u,go,out,cur,jobs,_⟩ := batch.run rfl rfl zero
  exact ⟨batch,u,go,Hardware.audited go,out,cur,jobs⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
