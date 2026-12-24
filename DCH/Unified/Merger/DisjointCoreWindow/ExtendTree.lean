module
public import DCH.Unified.Merger.DisjointCoreWindow.DirectInstall
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

variable {s t : ArchivePath.State} {z : SiteData} {h f : Heap}
  {vs : List Loc} {r : ℝ} {p q w : Word}

def add {α : Type} (right : Bool) (x : α) (xs : List α) :=
  if right then xs ++ [x] else x :: xs

def mutate (right : Bool) :=
  if right then fastSplitter.extendRight else fastSplitter.extendLeft

def extendsOrder (right : Bool) (k : ℝ) (es : List (ℝ × Word)) :=
  ∀ e ∈ es, if right then e.1 < k else k < e.1

theorem mutate_runs {n : ℕ} {k : ℝ} {v : Loc} {right : Bool}
    (rep : Rep (s.reg 0) (s.reg 24) (s.reg 25) z.entries n z.storage)
    (sp : Split s.heap z.storage f)
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = .ptr v.cache)
    (ord : extendsOrder right k z.entries) :
    ∃ t q g w, ((mutate right).bank 92).Runs s t w (f.keys.card+2*(z.entries.length+1)+1) ∧
      Split t.heap g f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) (add right (k,.ptr v.cache) z.entries) q g ∧
      w + fastSplitter.openPhi (add right (k,.ptr v.cache) z.entries) q ≤
        fastSplitter.openPhi z.entries n + fastSplitter.C ∧
      t.reg 32 = s.reg 32 ∧ t.reg 33 = s.reg 33 ∧ t.reg 34 = s.reg 34 ∧
      t.reg 35 = s.reg 35 ∧ t.reg 36 = s.reg 36 := by
  let u := s.base (R:=32) (K:=92)
  have go : ∃ t q g w, (mutate right).Runs u t w (f.keys.card+2*(z.entries.length+1)+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) (add right (k,.ptr v.cache) z.entries) q g ∧
      w + fastSplitter.openPhi (add right (k,.ptr v.cache) z.entries) q ≤
        fastSplitter.openPhi z.entries n + (SplitterFast.C_mut+4) := by
    cases right
    · exact fastSplitter.extendLeft_fast_runs (s:=u) rep sp.eq sp.sep key pay ord
    exact fastSplitter.extendRight_fast_runs (s:=u) rep sp.eq sp.sep key pay ord
  obtain ⟨t,q,g,w,run,hp,dis,tree,fee⟩ := go
  have call := (mutate right).bank_runs (s.extra (R:=32) (K:=92)) run
  unfold u at call
  rw [Store.extend_base] at call
  exact ⟨_,q,g,w,call,⟨hp,dis⟩,tree,fee.trans (Nat.add_le_add_left fastSplitter.change_le _),
    rfl,rfl,rfl,rfl,rfl⟩

theorem add_entries (same : z.keys.length = z.inner.length)
    (right : Bool) (k : ℝ) (v : Loc) :
    (add right k z.keys).zip ((add right v z.inner).map fun u => Word.ptr u.cache) =
      add right (k,.ptr v.cache) z.entries := by
  cases right
  · rfl
  simp only [add,ite_true,List.map_append,List.map_singleton,SiteData.entries]
  rw [List.zip_append (by simpa using same)];rfl

theorem paid {w q p : ℕ} (fee : w + q ≤ p + fastSplitter.C) :
    w + rate_sp*q + I_walk ≤ rate_sp*p + treeRate := by
  have a := Nat.mul_le_mul_left rate_sp fee
  rw [Nat.mul_add,Nat.mul_add] at a
  have b : w ≤ rate_sp*w := by simpa using Nat.mul_le_mul_right w rate_sp_pos
  have := treeRate_le
  omega

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow
