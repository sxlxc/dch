module
public import DCH.Unified.Merger.DisjointCore.Draft
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DisjointCore CertRefine
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open TieBookWrapper (Heap Split)
open scoped Classical

def walkReserve (xs : SplitterIO.Entries) (p : ℕ) :=
  rate_sp * fastSplitter.openPhi xs p + I_walk * xs.length

private theorem pay {r c a w p q m n price : ℕ} (room : r*c+a+64 ≤ price) (pos : 1 ≤ r) (fee : w+q ≤ p+c)
    (len : m+1 = n) :
    w+a+64+(r*q+price*m) ≤ r*p+price*n := by
  have h := Nat.mul_le_mul_left r fee
  have k := Nat.mul_le_mul_right w pos
  rw [Nat.one_mul] at k
  rw [Nat.mul_add,Nat.mul_add] at h
  rw [← len,Nat.mul_succ]
  omega

theorem walk_paid {xs ys : SplitterIO.Entries} {p q w : ℕ}
    (fee : w + fastSplitter.openPhi ys q ≤ fastSplitter.openPhi xs p + (SplitterFast.C_mut+4))
    (len : ys.length+1 = xs.length) :
    w+coreOracleCost+64+walkReserve ys q ≤ walkReserve xs p := by
  have cap := fee.trans (Nat.add_le_add_left fastSplitter.change_le _)
  exact pay walk_room rate_sp_pos cap len

def walkDelete (backward : Bool) :=
  if backward then fastSplitter.deleteMax else fastSplitter.deleteMin

def remainder (backward : Bool) (xs : SplitterIO.Entries) :=
  if backward then xs.dropLast else xs.tail

def removed (backward : Bool) (xs : SplitterIO.Entries) :=
  if backward then xs.getLast? else xs.head?

/-- A successful inversion step funds the physical end deletion, the
two-color comparison and 64 additional instructions from the removed item. -/
theorem walkDelete_runs {s : Splitter.Mem} {h f : Heap} {p : ℕ} {xs : SplitterIO.Entries}
    (backward : Bool) (ne : xs ≠ [])
    (rep : Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p h) (part : Split s.heap h f) :
    let ys := remainder backward xs
    let x := removed backward xs
    ∃ t q g w, (walkDelete backward).Runs s t w s.size ∧ Split t.heap g f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) ys q g ∧
      t.reg 29 = (x.map fun e => Word.scalar e.1).getD .nil ∧
      t.reg 30 = (x.map Prod.snd).getD .nil ∧
      w+coreOracleCost+64+walkReserve ys q ≤ walkReserve xs p := by
  have pos := List.length_pos_of_ne_nil ne
  cases backward
  · obtain ⟨t,q,g,w,run,hp,sep,out,key,val,fee⟩ :=
      fastSplitter.deleteMin_fast_runs rep part.eq part.sep
    exact ⟨_,_,_,_,run,⟨hp,sep⟩,out,key,val,walk_paid fee (by simp [remainder];omega)⟩
  obtain ⟨t,q,g,w,run,hp,sep,out,key,val,fee⟩ :=
    fastSplitter.deleteMax_fast_runs rep part.eq part.sep
  exact ⟨_,_,_,_,run,⟨hp,sep⟩,out,key,val,walk_paid fee (by simp [remainder];omega)⟩

theorem archive_append (a b : List SiteData) :
    archiveReserve (a++b) = archiveReserve a + archiveReserve b := by simp [archiveReserve]

theorem archive_frame {old new : List SiteData} {work fee : ℕ} (pre post : List SiteData)
    (step : work + archiveReserve new ≤ archiveReserve old + fee) :
    work + archiveReserve (pre ++ new ++ post) ≤ archiveReserve (pre ++ old ++ post) + fee := by
  simp only [archive_append]
  omega

end DCH.Unified.Merger.DisjointCoreFront
