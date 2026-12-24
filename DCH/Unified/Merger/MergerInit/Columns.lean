module

public import DCH.Unified.Merger.MergerInit.Certified
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Machine
open DCH.Perturb.Sparse.Physical (encode)

def colMap := Banks.right (predRegs polyOrient) symCmpXRegs
def compareCols (a b d : R) : Code :=
  seq (rCopy (low a) (high (colMap regLeft)))
    (seq (rCopy (low b) (high (colMap regRight)))
      (seq (RegisterMap.program symCmpXRoutine (colMap.trans high))
        (rCopy (high (colMap regOut)) (low d))))

theorem compareCols_runs {s : Mem} {a b : R} {x y : SymX} (d : R)
    (ha : Gaps.column s.heap (s.reg a) x) (hb : Gaps.column s.heap (s.reg b) y) :
    Run (compareCols a b d) s (s.put d (value (symCmpX x y))) (symCmpXClock+6) s.size := by
  obtain ⟨i,pi,li⟩ := ha
  obtain ⟨j,pj,lj⟩ := hb
  intro e
  let ι := colMap
  let ι' := ι.trans high
  let g := Function.update e (ι regLeft) (.ptr i)
  let f := Function.update g (ι regRight) (.ptr j)
  let u := s.extend f
  have first : (rCopy (low a) (high (ι regLeft))).Runs (s.extend e) (s.extend g) 1 s.size := by
    have run := rCopy_runs (s.extend e) (low a) (high (ι regLeft))
    rw [read_low,pi,show (s.extend e).put (high (ι regLeft)) (.ptr i) = s.extend g from Banks.put_right ..] at run
    exact run
  have second : (rCopy (low b) (high (ι regRight))).Runs (s.extend g) u 1 s.size := by
    have run := rCopy_runs (s.extend g) (low b) (high (ι regRight))
    rw [read_low,pj,show (s.extend g).put (high (ι regRight)) (.ptr j) = u from Banks.put_right ..] at run
    exact run
  have rd (k : Fin symCmpXRegs) : (RegisterMap.gather ι' u).reg k = f (ι k) := Banks.right_reg ..
  have ne : ι regLeft ≠ ι regRight := fun h => Nat.zero_ne_one (congrArg Fin.val (ι.injective h))
  obtain ⟨v,run,heap,_,_,out⟩ := symCmpXRoutine_runs i j x y (RegisterMap.gather ι' u)
    li lj (by rw [rd];simp [f,g,ne]) (by rw [rd];simp [f])
  have go := RegisterMap.runs _ ι' u.reg run
  rw [RegisterMap.store_gather] at go
  let t := RegisterMap.store ι' u.reg v
  have base : t.base (R:=16) (K:=K) = s := by
    have eq : (t.base (R:=16) (K:=K)).reg = s.reg := by
      funext j
      refine (RegisterMap.outside ι' u.reg v.reg ?_).trans (read_low ..)
      intro a eq
      have bad := congrArg Fin.val eq
      change 16+(ι a).val = j.val at bad
      omega
    exact Store.mk.injEq .. |>.mpr ⟨eq,heap⟩
  have get : t.reg (high (ι regOut)) = .scalar (encode (symCmpX x y)) :=
    (RegisterMap.inside ι' u.reg v.reg regOut).trans out
  have finish := rCopy_runs t (high (ι regOut)) (low d)
  rw [get] at finish
  have ret : (t.put (low d) (.scalar (encode (symCmpX x y)))) =
      (s.put d (.scalar (encode (symCmpX x y)))).extend (t.extra (R:=16) (K:=K)) := by
    rw [← base]
    generalize eq : (t.base (R:=16) (K:=K)) = a
    have et : t = a.extend (t.extra (R:=16) (K:=K)) := by rw [← eq,Store.extend_base]
    conv => lhs; arg 1; rw [et]
    have changeReg (w : Word) (g : Extra) : (a.extend g).put (low d) w = (a.put d w).extend g := by
      simp only [Store.put,Store.extend,Store.mk.injEq,and_true]
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · by_cases h : j = d <;> simp [low,h]
      have ne : Fin.natAdd 16 j ≠ low d := by
        intro he;have hv := congrArg Fin.val he;change 16+j.val = d.val at hv;omega
      rw [Function.update_of_ne ne];simp
    exact changeReg ..
  rw [ret] at finish
  have sz : t.size = s.size := congrArg Store.size base
  refine ⟨_,(Routine.seq_runs (low 8) first (Routine.seq_runs (low 8) second
    (Routine.seq_runs (low 8) go finish))).mono (by omega) ?_⟩
  change max s.size (max s.size (max s.size t.size)) ≤ s.size
  simp [sz]

end Machine
end DCH.Unified.Merger.MergerInit
