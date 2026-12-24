module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Restore
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def saveLeft : Step S 10 := .seq savePair (.clear srcRoot)

def reinsert : Code := Routine.seq gReg (saveLeft.toRoutine gReg)
  (Routine.seq gReg (finishRoutine.bank 4) (returnPair.toRoutine gReg))

def reinsertCost := K_del * finishCost 0 + 8

theorem reinsert_runs {s : Mem} {xs ys : List Item} {m : Item} {phi : ℕ} {f : Rows}
    (ap : Apart xs m ys phi f s.base) (sort : List.Pairwise (· < ·) ((m :: ys).map Item.key)) :
    ∃ t q k, reinsert.Runs s t k (max s.size (t.size + 1)) ∧ Divided xs (m :: ys) q f t ∧
      k + C_pot_split * q ≤ C_pot_split * phi + reinsertCost ∧
      t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 ∧ t.reg 27 = s.reg 27 := by
  obtain ⟨a,b,c,l,r,p,q,host,hh,dc,db,da,ml,mr,kc,ic,gl,gr,rfl⟩ := ap.parts
  let v := (s.put stopReg (s.reg srcRoot)).put srcRoot .nil
  have st : (saveLeft.toRoutine gReg).Runs s v 3 s.size :=
    (saveLeft.sound gReg (Step.exec_seq (Step.exec_copy _ _ _) (Step.exec_clear _ _))).1
  have em : Model (v.base.reg rRoot) [] 0 ∅ := .inl ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨x,z,rt,u,w,run,hx,dz,xr,mz,hw⟩ :=
    finishRoutine_runs em mr kc ic (by rw [Finmap.empty_union]; exact hh)
      (fun _ h => (Finmap.notMem_empty h).elim) dc db ap.item gr ap.pay ap.nil
      (fun h => (h rfl).elim) sort
  obtain ⟨y,py,hy,yg,keep⟩ := bankRun run
  let t := (y.put accRoot (y.reg srcRoot)).put srcRoot (y.reg stopReg)
  have ret : (returnPair.toRoutine gReg).Runs y t 3 y.size :=
    (returnPair.sound gReg (Step.exec_seq (Step.exec_copy _ _ _) (Step.exec_copy _ _ _))).1
  have full := Routine.seq_runs gReg st (Routine.seq_runs gReg py ret)
  have gl' : t.reg srcRoot = .ptr l := (keep stopReg (by decide)).trans gl
  have gr' : t.reg accRoot = .ptr rt := (yg rRoot).trans xr
  have d := (Finmap.disjoint_union_right ..).mp dz
  refine ⟨t,p+u,_,full.mono le_rfl ?_,⟨a,z,_,_,?_,Finmap.Disjoint.symm _ _ d.1,
    (Finmap.disjoint_union_left ..).mpr ⟨da,d.2⟩,.inr ⟨_,gl',ml⟩,.inr ⟨_,gr',mz⟩,rfl⟩,?_,keep 25 (by decide),keep 26 (by decide),keep 27 (by decide)⟩
  · have ty : t.size = x.size := congrArg (fun a : Rows => a.keys.card) hy
    have yt : y.size = t.size := rfl
    have vs : v.base.size = s.size := rfl
    omega
  · change y.heap = _
    rw [hy,hx,← Finmap.union_assoc,Finmap.union_comm_of_disjoint d.1]
  · change w + K_split * u ≤ K_split * (0 + q) + finishCost 0 at hw
    have le := Nat.mul_le_mul_left K_del hw
    have dw : w ≤ K_del * w := Nat.le_mul_of_pos_left _ (by unfold K_del; omega)
    unfold C_pot_split C_pot_join reinsertCost
    simp only [Nat.zero_add,Nat.mul_add,← Nat.mul_assoc] at le ⊢
    omega
