module

public import DCH.Unified.Merger.SiteWorklist.Fringe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion

/-- A suspended site with two old selected endpoints has positive
width precisely on the sides with distinct endpoint fingers. -/
def prune : Splitter.Code := ifEq 24 25 (dispose false)
  (ifEq 8 9 (dispose true) (.skip _ _))

inductive Opened (s : Splitter.Mem) (l r : Entries) (f : Rows 10) : ℕ → Prop
  | left {a p} (lo : 1 < l.length) (hi : r.length = 1)
      (heap : s.heap = a ∪ f) (sep : a.Disjoint f) (rep : Tree s false l p a) :
      Opened s l r f (physSplitter.scale*p)
  | right {b q} (lo : l.length = 1) (hi : 1 < r.length)
      (heap : s.heap = b ∪ f) (sep : b.Disjoint f) (rep : Tree s true r q b) :
      Opened s l r f (physSplitter.scale*q)
  | both {a b p q} (lo : 1 < l.length) (hi : 1 < r.length)
      (heap : s.heap = a ∪ b ∪ f) (d : a.Disjoint b) (sep : (a ∪ b).Disjoint f)
      (left : Tree s false l p a) (right : Tree s true r q b) :
      Opened s l r f (physSplitter.scale*(p+q))

theorem prune_runs {s : Splitter.Mem} {l r : Entries} {f : Rows 10} {m : Item} {z}
    (rep : Splitter.Full.Output s l r m f z) (lo : 1 ≤ l.length) (hi : 1 ≤ r.length)
    (width : 2 < l.length+r.length) :
    ∃ t y, prune.Runs s t 57 s.size ∧ Opened t l r f y ∧ y ≤ z := by
  obtain ⟨_,_,a,b,p,q,h,d,sep,left,right,rfl⟩ := rep
  have ll : s.reg 24 = s.reg 25 ↔ l.length ≤ 1 := fingers (b:=false) (s:=s) left
  have rr : s.reg 8 = s.reg 9 ↔ r.length ≤ 1 := fingers (b:=true) (s:=s) right
  obtain ⟨af,bf⟩ := rows_disjoint_union_left.mp sep
  rw [rows_union_assoc] at h
  by_cases u : l.length ≤ 1
  · obtain ⟨t,run,heap,tr⟩ := dispose_runs (s:=s) (b:=false) left u right h
      (rows_disjoint_union_right.mpr ⟨d,af⟩)
    exact ⟨t,_,(ifEq_true (ll.mpr u) run).mono (by omega) (by simp),
      .right (by omega) (by omega) heap bf tr,
      Nat.mul_le_mul_left _ (Nat.le_add_left ..)⟩
  by_cases v : r.length ≤ 1
  · obtain ⟨h',d',_⟩ := Splitter.Full.flipHeap h (rows_disjoint_union_right.mpr ⟨d,af⟩) bf
    obtain ⟨t,run,heap,tr⟩ := dispose_runs (s:=s) (b:=true) right v left h' d'
    exact ⟨t,_,(ifEq_false (mt ll.mp u) (ifEq_true (rr.mpr v) run)).mono le_rfl (by simp),
      .left (by omega) (by omega) heap af tr,Nat.mul_le_mul_left _ (Nat.le_add_right ..)⟩
  rw [←rows_union_assoc] at h
  exact ⟨s,_,(ifEq_false (mt ll.mp u) (ifEq_false (mt rr.mp v) (Routine.skip_runs s))).mono
    (by omega) (by simp),.both (by omega) (by omega) h d sep left right,le_rfl⟩

def reopen := seq query (embed (prune.bank 16))

theorem reopen_split {s : Memory} {x : Site} {f : Rows 10} {c : ProtectedColoring x.inner.length}
    {g : Rows 10} (ld : Loaded (view s) x.cell) (nil : (view s).reg 33 = .nil)
    (ok : Compatible x g c) (heap : s.heap = g ∪ f) (sep : g.Disjoint f)
    (ready : Ready f x c) (width : 2 ≤ x.inner.length) (available : ∃ i, c.Uncolored i) :
    ∃ t y work i m, reopen.Runs s t work (f.keys.card+room x) ∧
      c.Uncolored i ∧ x.inner[i-1]? = some (Item.key m,m.payload) ∧
      Opened (low (view t)) (x.inner.take i) (x.inner.drop (i-1)) f y ∧
      saved (view s) (view t) ∧ work+rate*y ≤ rate*x.phi + price x + 58 := by
  obtain ⟨u,z,w,go,ans,keep,fee⟩ := query_runs ld nil ok heap sep ready
  obtain ⟨i,m,hit,idx,out⟩ := forced_split ans available
  obtain ⟨lo,hi⟩ := hit.real
  obtain ⟨a,y,run,opened,le⟩ := prune_runs out (by simp;omega)
    (by rw [List.length_drop];omega) (by rw [List.length_drop,List.length_take];omega)
  have call := Routine.bank_runs _ ((view u).extra (R:=32) (K:=16)) run
  unfold low at call
  rw [Store.extend_base] at call
  obtain ⟨t,fin,e⟩ := embed_runs (s:=u) call
  have sz : (low (view u)).size ≤ f.keys.card+room x := go.output_size
  unfold low at sz
  have paid := Nat.mul_le_mul_left rate le
  refine ⟨t,y,_,i,m,(Routine.seq_runs (bank 33) go fin).mono le_rfl (by omega),
    hit,idx,?_,keep.trans ?_,by omega⟩
  · rw [e,low,Store.base_extend];exact opened
  rw [e]
  intro j hj
  let k : Fin 16 := ⟨j.val-32,by omega⟩
  have eq : j = Fin.natAdd 32 k := by apply Fin.ext; simp [k];omega
  rw [eq]
  simp [Store.extend,Store.extra]

end Inversion

end DCH.Unified.Merger.SiteWorklist
