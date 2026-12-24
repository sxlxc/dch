module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Pair
public import DCH.Unified.Merger.FingerTree24SplitJoin.Divide
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def C_pot_split := C_pot_join

def savePair : Step S 10 := .copy srcRoot stopReg
def returnPair : Step S 10 := .seq (.copy srcRoot accRoot) (.copy stopReg srcRoot)

def pairedSplit : Code :=
  Routine.seq gReg (pairRoutine.bank 4)
    (Routine.seq gReg (savePair.toRoutine gReg)
      (Routine.seq gReg (prependRoutine.bank 4) (returnPair.toRoutine gReg)))

def pairedCost (h : ℕ) := pairCost h + K_del * prependCost + 7

theorem pairedWork {p q z w h : ℕ}
    (hw : w + K_split * z ≤ K_split * q + prependCost) :
    pairCost h + 1 + (1 + 1 + (w + 1 + 3)) + C_pot_split * (p + z) ≤
      C_pot_split * (p + q) + pairedCost h := by
  have le := Nat.mul_le_mul_left K_del hw
  have dw : w ≤ K_del * w := Nat.le_mul_of_pos_left _ (by unfold K_del; omega)
  unfold C_pot_split C_pot_join pairedCost
  simp only [Nat.mul_add,← Nat.mul_assoc] at le ⊢
  omega

theorem pairedSplit_runs {A B : ℕ} {l : NTree A} {r : NTree B} {m : Item}
    {a f : Rows} {s : Mem} (j : Cutting l m r 0 a f) (hh : s.heap = a ∪ f)
    (gl : s.reg srcRoot = .ptr l.rootAddr) (gm : s.reg srcItem = .ptr m.addr)
    (gr : s.reg accRoot = .ptr r.rootAddr) (gn : s.reg (lo rNull) = .nil) :
    ∃ t q w, pairedSplit.Runs s t w (max s.size (t.size + 1)) ∧
      Divided l.inOrder (m :: r.inOrder) q f t ∧
      w + C_pot_split * q ≤ C_pot_split * (l.credit + r.credit) + pairedCost (min A B) := by
  obtain ⟨g,b,c,run,d,df,ml,hd,root,io,_⟩ := pairRoutine_runs (g := s.base.reg) j gl gm gr gn
  have eq : s.base = ⟨s.base.reg,a ∪ f⟩ := by rw [← hh]; rfl
  rw [← eq] at run
  obtain ⟨u,br,hu,ug,_⟩ := bankRun run
  let v := u.put stopReg (u.reg srcRoot)
  have st : (savePair.toRoutine gReg).Runs u v 1 u.size :=
    (savePair.sound gReg (Step.exec_copy _ _ _)).1
  have hv : v.base.heap = c ∪ (b ∪ f) := by
    change u.heap = _
    rw [hu]; dsimp only
    rw [Finmap.union_comm_of_disjoint d,Finmap.union_assoc]
  have dc := (Finmap.disjoint_union_right ..).mpr
    ⟨Finmap.Disjoint.symm _ _ d,((Finmap.disjoint_union_left ..).mp df).2⟩
  have io' : Handles r m v.base.reg := ⟨(ug _).trans io.gm,(ug _).trans io.gr,
    (ug _).trans io.gy,(ug _).trans io.gn⟩
  have sort := j.sorted
  simp only [sequenceOf,List.append_assoc,List.singleton_append,List.map_append,List.pairwise_append] at sort
  obtain ⟨x,z,p,q,w,pr,hx,dz,xr,mr,hw⟩ := prependRoutine_runs hd dc io' sort.2.1
  have ev : v.base = ⟨v.base.reg,c ∪ (b ∪ f)⟩ := by rw [← hv]
  rw [← ev] at pr
  obtain ⟨y,py,hy,yg,keep⟩ := bankRun pr
  let t := (y.put accRoot (y.reg srcRoot)).put srcRoot (y.reg stopReg)
  have ret : (returnPair.toRoutine gReg).Runs y t 3 y.size :=
    (returnPair.sound gReg (Step.exec_seq (Step.exec_copy _ _ _) (Step.exec_copy _ _ _))).1
  have full := Routine.seq_runs gReg br (Routine.seq_runs gReg st (Routine.seq_runs gReg py ret))
  have dl := (Finmap.disjoint_union_right ..).mp dz
  have db := Finmap.Disjoint.symm _ _ dl.1
  have gl' : t.reg srcRoot = .ptr l.rootAddr :=
    (keep stopReg (by decide)).trans ((ug rRoot).trans root)
  have gr' : t.reg accRoot = .ptr p := (yg rRoot).trans xr
  refine ⟨t,l.credit + q,_,full.mono le_rfl ?_,⟨b,z,_,_,?_,db,?_,.inr ⟨_,gl',ml⟩,
    .inr ⟨_,gr',mr⟩,rfl⟩,pairedWork hw⟩
  · have su := br.output_size
    have ty : t.size = x.size := congrArg (fun a : Rows => a.keys.card) hy
    have yt : y.size = t.size := rfl
    have ss : s.size = (a ∪ f).keys.card := by rw [Store.size,hh]
    omega
  · change y.heap = _
    rw [hy,hx,← Finmap.union_assoc,Finmap.union_comm_of_disjoint dl.1]
  · exact (Finmap.disjoint_union_left ..).mpr ⟨((Finmap.disjoint_union_left ..).mp df).1,dl.2⟩
