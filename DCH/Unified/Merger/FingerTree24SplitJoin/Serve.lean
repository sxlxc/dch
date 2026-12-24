module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Batch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def serveRight := Routine.seq gReg (feedLoop true) (feedOne true)

variable {s : Mem} {a b c f : Rows} {l r : Wing} {m : Item} {xs ys : List Item}

theorem serveLeft_runs (ba : Batch false m xs l a)
    (hh : s.heap = a ∪ f) (d : a.Disjoint f) (gl : s.reg accRoot = l.root)
    (ep : s.reg accItem = endWord true l.body) (gi : s.reg srcItem = endWord false (xs ++ m :: ys))
    (gm : s.reg stopReg = .ptr m.addr) (sort : List.Pairwise (· < ·) ((l.body ++ xs).map Item.key)) :
    ∃ t z q k, (feedLoop false).Runs s t k (f.keys.card + 2*(l.body ++ xs).length + 1) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ Model (t.reg accRoot) (l.body ++ xs) q z ∧
      t.reg srcRoot = s.reg srcRoot ∧ t.reg stopReg = .ptr m.addr ∧
      k + C_pot_split * q ≤ C_pot_split * l.credit + feedCost * xs.length + 1 := by
  obtain ⟨x,p,rfl,dx,sx,ml⟩ := ba
  rw [Finmap.union_assoc] at hh
  rw [Finmap.disjoint_union_left] at d
  rw [← gl] at ml
  have cur : s.reg srcItem = endWord false (xs ++ [m]) := by rw [gi]; cases xs <;> rfl
  obtain ⟨t,z,q,k,run,ht,dz,mt,rt,_,_,st,cost⟩ := feedLoop_runs (back := false) l.body xs hh
    ((Finmap.disjoint_union_right ..).mpr ⟨dx,d.1⟩) d.2 sx ml ep cur gm sort
  rw [List.length_append]
  exact ⟨t,z,q,k,run,ht,dz,mt,rt,st,cost⟩

theorem serveRight_runs (ba : TailBatch m ys r a)
    (hh : s.heap = a ∪ f) (d : a.Disjoint f) (gr : s.reg accRoot = r.root)
    (ep : s.reg accItem = endWord false r.body) (gi : s.reg srcItem = endWord true (xs ++ m :: ys))
    (gm : s.reg stopReg = .ptr m.addr) (sort : List.Pairwise (· < ·) ((m :: (ys ++ r.body)).map Item.key)) :
    ∃ t z q k, serveRight.Runs s t k (f.keys.card + 2*(m :: (ys ++ r.body)).length + 1) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ Model (t.reg accRoot) (m :: (ys ++ r.body)) q z ∧
      t.reg srcRoot = s.reg srcRoot ∧
      k + C_pot_split * q ≤ C_pot_split * r.credit + feedCost * (ys.length+1) + 1 := by
  obtain ⟨b,c,host,rfl,dc,⟨y,p,rfl,dy,sy,mr⟩,kc,ic⟩ := ba
  rw [Finmap.union_assoc,Finmap.union_assoc] at hh
  simp only [Finmap.disjoint_union_left] at d dc
  rw [← gr] at mr
  have cur : s.reg srcItem = endWord false (ys.reverse ++ [m]) := by
    rw [gi]; simp [endWord,List.getLast?_append,List.head?_append,List.getLast?_cons]
  have eq : view true (r.body.reverse ++ ys.reverse) = ys ++ r.body := by simp [view]
  have eq' : view true r.body.reverse = r.body := by simp [view]
  rw [List.map_cons,List.pairwise_cons] at sort
  obtain ⟨u,z,q,k,run,hu,dz,mt,rt,it,ai,_,cost⟩ := feedLoop_runs (back := true) r.body.reverse ys.reverse hh
    ((Finmap.disjoint_union_right ..).mpr ⟨dy,(Finmap.disjoint_union_right ..).mpr ⟨dc.1,d.1.1⟩⟩)
    ((Finmap.disjoint_union_right ..).mpr ⟨dc.2,d.1.2⟩) sy (by rw [eq']; exact mr)
    (by rw [eq']; exact ep) cur gm (by rw [eq]; exact sort.2)
  rw [eq] at mt ai
  obtain ⟨zc,zf⟩ := (Finmap.disjoint_union_right ..).mp dz
  rw [← Finmap.union_assoc,Finmap.union_comm_of_disjoint zc,Finmap.union_assoc] at hu
  obtain ⟨row,hl,_⟩ := id ic
  obtain ⟨t,w,q',j,tail,ht,dw,model,rs,_,_,_,work⟩ :=
    feedOne_runs (back := true) hu ((Finmap.disjoint_union_right ..).mpr
      ⟨Finmap.Disjoint.symm _ _ zc,d.2⟩) zf kc ic hl it mt ai
      (fun _ hi => sort.1 _ (List.mem_map_of_mem hi))
  have full := Routine.seq_runs gReg run tail
  refine ⟨t,w,q',_,full.mono le_rfl ?_,ht,dw,model,rs.trans rt,?_⟩
  · simp only [List.length_reverse,rows_union_card d.2,kc,Finset.card_singleton,
      List.length_cons,List.length_append]; omega
  · rw [List.length_reverse] at cost
    rw [Nat.mul_succ]; unfold C_pot_split; omega
