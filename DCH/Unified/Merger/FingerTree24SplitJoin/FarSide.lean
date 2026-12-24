module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Reconnect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def launch (right : Bool) : Step S 10 :=
  .seq (if right then .seq (.copy srcRoot 24) (.copy accRoot srcRoot) else .copy accRoot 24)
    (.copy 25 srcItem)

def finishSide (right : Bool) := Routine.seq gReg ((launch right).toRoutine gReg)
  (Routine.seq gReg inside (reconnect right))

def sideCost := insideCost + C_join + 24

theorem sideCharge {w k x y q r z i j n : ℕ}
    (inner : w + C_pot_split * (x+y) ≤ C_pot_split * q + insideCost * (1 + Nat.log 2 (n+1)))
    (outer : k + C_pot_split * z ≤ C_pot_split * (x+y+r) +
      C_join * (1 + Nat.log 2 (min i j + 1)) + 16)
    (le : min i j ≤ n) :
    5 + 1 + (w + 1 + k) + C_pot_split * z ≤
      C_pot_split * (q+r) + sideCost * (1 + Nat.log 2 (n+1)) := by
  have lt := Nat.mul_le_mul_left C_join (Nat.add_le_add_left
    (Nat.log_mono_right (b := 2) (Nat.add_le_add_right le 1)) 1)
  rw [Nat.mul_add C_pot_split (x+y)] at outer
  rw [Nat.mul_add C_pot_split q,sideCost,Nat.add_mul,Nat.add_mul,Nat.mul_add 24]
  omega

variable {s : Mem} {f : Rows} {xs ys zs : List Item} {m : Item} {phi : ℕ}

theorem finishLeft_runs (d : Divided (xs ++ m :: ys) zs phi f s)
    (gp : s.reg 25 = .ptr m.addr)
    (gx : s.reg 26 = endWord true (m :: ys)) (gy : s.reg 27 = endWord false zs)
    (sort : List.Pairwise (· < ·) (((m :: ys) ++ zs).map Item.key)) :
    ∃ t z k, (finishSide false).Runs s t k (f.keys.card + 2*(xs.length + (m :: ys).length + zs.length) + 2) ∧
      Divided xs ((m :: ys) ++ zs) z f t ∧
      k + C_pot_split * z ≤ C_pot_split * phi + sideCost * (1 + Nat.log 2 ((xs ++ m :: ys).length + 1)) := by
  have size := d.card_le
  obtain ⟨a,b,p,q,hh,dab,df,ml,mr,rfl⟩ := d.trees
  obtain ⟨af,bf⟩ := (Finmap.disjoint_union_left ..).mp df
  rw [Finmap.union_assoc] at hh
  rcases ml with ⟨_,em,_⟩|⟨root,gl,model⟩
  · simp at em
  let u := (s.put 24 (s.reg accRoot)).put srcItem (s.reg 25)
  have init : (launch false).exec s = some u := rfl
  obtain ⟨v,n,w,run,part,keep,cost⟩ := inside_runs (s := u) model hh
    ((Finmap.disjoint_union_right ..).mpr ⟨dab,af⟩) gl gp
  obtain ⟨x,y,i,j,hv,dx,dv,mx,my,rfl⟩ := part.trees
  obtain ⟨xy,xf⟩ := (Finmap.disjoint_union_right ..).mp dv
  obtain ⟨xb,yb⟩ := (Finmap.disjoint_union_left ..).mp xy
  obtain ⟨fx,fy⟩ := (Finmap.disjoint_union_left ..).mp xf
  have byx : b.Disjoint x := Finmap.Disjoint.symm _ _ xb
  have head : v.heap = y ∪ b ∪ (x ∪ f) := by
    rw [hv,Finmap.union_comm_of_disjoint dx,Finmap.union_assoc,← Finmap.union_assoc (s₁ := x),
      Finmap.union_comm_of_disjoint xb,Finmap.union_assoc,Finmap.union_assoc]
  have dis : (y ∪ b).Disjoint (x ∪ f) := by
    simp only [Finmap.disjoint_union_left,Finmap.disjoint_union_right]
    exact ⟨⟨Finmap.Disjoint.symm _ _ dx,byx⟩,fy,bf⟩
  have bj : Model (v.reg 24) zs q b := by rw [keep.a]; exact mr
  obtain ⟨t,z,k,tail,done,work⟩ := connect_runs (s := v) (right := false) mx my bj head yb dis fx
    (keep.c.trans gx) (keep.d.trans gy) sort
  have full := Routine.seq_runs gReg ((launch false).sound gReg init).1 (Routine.seq_runs gReg run tail)
  refine ⟨t,z,_,full.mono le_rfl ?_,done,?_⟩
  · have := mr.card_le
    rw [List.length_append] at size
    have az : (launch false).allocs = 0 := rfl
    rw [az,rows_union_card bf]; omega
  · rw [show j+q+i = i+j+q by omega] at work
    have le := sideCharge cost work (by rw [List.length_append]; omega)
    change 3 + 1 + (w+1+k) + _ ≤ _
    omega

theorem finishRight_runs (d : Divided zs (xs ++ m :: ys) phi f s)
    (gp : s.reg 25 = .ptr m.addr)
    (gx : s.reg 26 = endWord true zs) (gy : s.reg 27 = endWord false xs)
    (sort : List.Pairwise (· < ·) ((zs ++ xs).map Item.key)) :
    ∃ t z k, (finishSide true).Runs s t k (f.keys.card + 2*(zs.length + (xs.length + (m :: ys).length)) + 2) ∧
      Divided (zs ++ xs) (m :: ys) z f t ∧
      k + C_pot_split * z ≤ C_pot_split * phi + sideCost * (1 + Nat.log 2 ((xs ++ m :: ys).length + 1)) := by
  have size := d.card_le
  obtain ⟨b,a,q,p,hh,dba,df,ml,mr,rfl⟩ := d.trees
  obtain ⟨bf,af⟩ := (Finmap.disjoint_union_left ..).mp df
  rw [Finmap.union_comm_of_disjoint dba,Finmap.union_assoc] at hh
  rcases mr with ⟨_,em,_⟩|⟨root,gr,model⟩
  · simp at em
  let u := ((s.put 24 (s.reg srcRoot)).put srcRoot (s.reg accRoot)).put srcItem (s.reg 25)
  have init : (launch true).exec s = some u := rfl
  obtain ⟨v,n,w,run,part,keep,cost⟩ := inside_runs (s := u) model hh
    ((Finmap.disjoint_union_right ..).mpr ⟨Finmap.Disjoint.symm _ _ dba,af⟩) gr gp
  obtain ⟨x,y,i,j,hv,dx,dv,mx,my,rfl⟩ := part.trees
  obtain ⟨xy,xf⟩ := (Finmap.disjoint_union_right ..).mp dv
  obtain ⟨xb,yb⟩ := (Finmap.disjoint_union_left ..).mp xy
  obtain ⟨fx,fy⟩ := (Finmap.disjoint_union_left ..).mp xf
  have head : v.heap = b ∪ x ∪ (y ∪ f) := by
    rw [hv,← Finmap.union_assoc,Finmap.union_comm_of_disjoint xy,← Finmap.union_assoc,Finmap.union_assoc]
  have dis : (b ∪ x).Disjoint (y ∪ f) := by
    simp only [Finmap.disjoint_union_left,Finmap.disjoint_union_right]
    exact ⟨⟨Finmap.Disjoint.symm _ _ yb,dx⟩,bf,fx⟩
  have bj : Model (v.reg 24) zs q b := by rw [keep.a]; exact ml
  obtain ⟨t,z,k,tail,done,work⟩ := connect_runs (s := v) (right := true) my bj mx head
    (Finmap.Disjoint.symm _ _ xb) dis fy (keep.c.trans gx) (keep.d.trans gy) sort
  have full := Routine.seq_runs gReg ((launch true).sound gReg init).1 (Routine.seq_runs gReg run tail)
  refine ⟨t,z,_,full.mono le_rfl ?_,done,?_⟩
  · have := ml.card_le
    rw [List.length_append] at size
    have az : (launch true).allocs = 0 := rfl
    rw [az,rows_union_card bf]; omega
  · rw [show q+i+j = i+j+q by omega] at work
    rw [Nat.add_comm q p]
    exact sideCharge cost work (by rw [List.length_append]; omega)
