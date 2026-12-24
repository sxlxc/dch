module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Call
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


structure Partition (back : Bool) (xs ys : List Item) (phi : ℕ) (f : Rows) (s : Mem) : Prop where
  src : s.reg srcItem = endWord back xs
  dst : s.reg accItem = endWord (!back) ys
  trees : ∃ a b p q, s.heap = a ∪ (b ∪ f) ∧ a.Disjoint (b ∪ f) ∧ b.Disjoint f ∧
    Model (s.reg srcRoot) xs p a ∧ Model (s.reg accRoot) ys q b ∧ phi = p + q

variable {s : Mem} {f : Rows} {back : Bool} {xs ys : List Item} {m : Item} {phi : ℕ}

theorem Partition.size (h : Partition back xs ys phi f s) :
    s.size ≤ f.keys.card + 2 * (xs.length + ys.length) := by
  obtain ⟨a,b,p,q,hh,da,db,ha,hb,_⟩ := h.trees
  rw [Store.size,hh,rows_union_card da,rows_union_card db]
  have := ha.card_le
  have := hb.card_le
  omega

def moveRoutine (back : Bool) :=
  Routine.seq gReg ((extractEnd back).bank 4) (callJoin back)

def moveCost := K_split * extractCost + C_pot_join + callCost + 3

theorem moveRoutine_runs (h : Partition back (atEnd back xs m) ys phi f s)
    (ne : xs ≠ []) (lt : ∀ y ∈ ys, if back then m.key < y.key else y.key < m.key) :
    ∃ t phi' k, (moveRoutine back).Runs s t k
        (f.keys.card + 2 * (xs.length + 1 + ys.length) + 1) ∧
      Partition back xs (atEnd (!back) ys m) phi' f t ∧ t.reg stopReg = s.reg stopReg ∧
      k + 2 + C_pot_join * phi' ≤ C_pot_join * phi + moveCost := by
  obtain ⟨a,b,p,q,hh,da,db,source,acc,rfl⟩ := h.trees
  have gm : s.reg srcItem = .ptr m.addr := h.src.trans (atEnd_word ..)
  obtain ⟨u,a',c,rt,p',k,run,hu,dc,da',item,key,pay,nx,root,hm,one,cost⟩ :=
    extractEnd_runs (s := s.base) source ne hh da gm
  obtain ⟨v,bank,vh,vr,save⟩ := bankRun run
  have hd : a'.Disjoint b := ((Finmap.disjoint_union_right ..).mp da').1
  have af := ((Finmap.disjoint_union_right ..).mp da').2
  have df := (Finmap.disjoint_union_right ..).mp dc
  have cb := (Finmap.disjoint_union_right ..).mp df.2
  have ba := Finmap.Disjoint.symm _ _ hd
  have heap : v.heap = c ∪ b ∪ (a' ∪ f) := by
    rw [vh, hu, ← Finmap.union_assoc (s₁ := a'), Finmap.union_comm_of_disjoint hd,
      Finmap.union_assoc, Finmap.union_assoc]
  have disj : (c ∪ b).Disjoint (a' ∪ f) := by
    simp only [Finmap.disjoint_union_left, Finmap.disjoint_union_right]
    exact ⟨⟨df.1,ba⟩,cb.2,db⟩
  have acc' : Model (v.reg accRoot) ys q b := by
    change Model (v.reg (lo rKey)) _ _ _
    rw [vr, key]; exact acc
  obtain ⟨t,z,q',w,call,ht,dz,model,rs,ri,ai,stop,cost'⟩ :=
    callJoin_runs (back := back) one acc' ((vr _).trans item) ((vr _).trans root)
      ((vr _).trans (pay.trans h.dst)) heap cb.1 disj lt
  obtain ⟨za,zf⟩ := (Finmap.disjoint_union_right ..).mp dz
  have az := Finmap.Disjoint.symm _ _ za
  have part : Partition back xs (atEnd (!back) ys m) (p' + q') f t := by
    refine ⟨ri.trans ((vr _).trans nx), ai.trans (atEnd_word ..).symm,
      a', z, p', q', ?_, (Finmap.disjoint_union_right ..).mpr ⟨az,af⟩, zf, ?_, model, rfl⟩
    · rw [ht, ← Finmap.union_assoc, Finmap.union_comm_of_disjoint za, Finmap.union_assoc]
    · rw [rs, show v.reg srcRoot = u.reg rRoot from vr _]; exact hm
  have full := Routine.seq_runs gReg bank call
  refine ⟨t,_,_,full.mono le_rfl ?_,part,stop.trans (save _ (by decide)),?_⟩
  · have ss := h.size
    have ts := part.size
    rw [atEnd_length] at ss ts
    have le : u.size ≤ f.keys.card + 2 * (xs.length + 1 + ys.length) := by
      rw [Store.size, hu, rows_union_card dc, rows_union_card da', rows_union_card db]
      have := hm.card_le
      have := acc.card_le
      have h1 := one.card_le
      rw [List.length_singleton] at h1
      omega
    have hv : v.size = u.size := by rw [Store.size,vh]; rfl
    change max (s.size+1) (max v.size (t.size+1)) ≤ _
    omega
  · have hk := Nat.mul_le_mul_left K_split cost
    have kw : k ≤ K_split * k := Nat.le_mul_of_pos_left _ (by unfold K_split; omega)
    unfold moveCost
    unfold C_pot_join at cost' ⊢
    nlinarith
