module

public import DCH.Merger.ReestablishBuffer
public import DCH.Merger.AlignedArray
import Mathlib.Tactic

/-! Materialize a split-array window from an incident pointer.
Search work includes both ranks used to set the initial ray cursors.
A copy of each bounding incidence suffices outside the searched keys. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Reestablish
open Set Overlay
open scoped Classical
variable {R : Finset Point} {x lo hi : ℝ}
local notation "D" => UpperChain R

def Buffer.materialize (b : Buffer) := b.work+4*b.points.length

theorem Buffer.middle_le (b : Buffer) : b.middle.length≤b.points.length ∧ b.points.length≤b.middle.length+2 := by
  have left : b.previous.toList.length≤1 := by cases b.previous <;> simp
  have right : b.following.toList.length≤1 := by cases b.following <;> simp
  simp only [Buffer.points,List.length_append]
  omega

theorem Buffer.potential (b : Buffer) {L : List Point} (s : ColumnArray L)
    (size : s.keys.size=b.middle.length) : SplitArray.potential s.keys.size≤b.materialize := by
  rw [size,SplitArray.potential,materialize]
  have := b.middle_le
  omega

def alignWork (s : ColumnArray D) (lo hi : ℝ) :=
  (s.keys.search lo).2+(s.keys.search hi).2+12

/-- The global chain in the type indexes the representation proof.
The actual split store is built from the copied keys. -/
def ArrayRead (c : Cursor D x) (lo hi : ℝ) (a : AlignedArray D lo hi) (time : ℕ) : Prop :=
  let b := c.collect lo hi
  ∃(ord : b.points.Pairwise fun p q => p.1<q.1),
    let local_ := b.store ord
    a.store.keys.size=b.middle.length ∧ local_.keys.size=b.middle.length ∧
    (∀i (h : i<a.store.keys.size) (g : i<local_.keys.size),a.store.keys.get ⟨i,h⟩=local_.keys.get ⟨i,g⟩) ∧
    (∀z∈Icc lo hi,Spans D z → local_.vertical z=a.store.vertical z) ∧
    time=b.materialize+alignWork a.store lo hi

theorem alignWork_le (s : ColumnArray D) (lo hi : ℝ) :
    alignWork s lo hi≤6*s.keys.size+28 := by
  have one (u : ℝ) : (s.keys.search u).2≤3*s.keys.size+8 := by
    have h := splitArrayBound s.keys u
    change (s.keys.search u).2+_+_≤SplitArray.potential s.keys.size+8 at h
    unfold SplitArray.potential at h
    omega
  unfold alignWork
  have := one lo
  have := one hi
  omega

theorem Cursor.read_array (c : Cursor D x) (pos : x∈Icc lo hi) :
    ∃(a : AlignedArray D lo hi) (time : ℕ),ArrayRead c lo hi a time ∧
      time+a.credit≤18*openColumns D lo hi+79 := by
  let b := c.collect lo hi
  obtain ⟨big,ord,sz,sz',work,len,ok,points,keys⟩ := c.arrays pos (ColumnArray.build D (upperChain_increasing R))
  let a := AlignedArray.init big (upperChain_increasing R) lo hi (pos.1.trans pos.2) (fun z m => (ok z m).1)
  refine ⟨a,b.materialize+alignWork big lo hi,⟨ord,sz,sz',keys,points,rfl⟩,?_⟩
  have align := alignWork_le big lo hi
  have extra := b.middle_le
  change b.materialize+_+SplitArray.potential big.keys.size≤_
  rw [Buffer.materialize,SplitArray.potential]
  dsimp only [b] at *
  omega

end DCH.Merger.Reestablish
