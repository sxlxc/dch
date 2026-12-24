module
public import DCH.Unified.Merger.ColumnRay.Simulation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {p a b : Step R 10} {i j : Fin R} {q : Query} {s u : StoreCol}

theorem Query.keep (h : q.loaded s) (e : bankRegs u = bankRegs s) : q.loaded u := by
  unfold Query.loaded;rw [e];exact h

theorem Sim.seq (ha : Sim a) (hb : Sim b) : Sim (.seq a b) := by
  intro wall
  obtain ⟨A,m,one⟩ := ha wall
  obtain ⟨B,n,two⟩ := hb wall
  refine ⟨.seq (port 27) A B,m+1+n,?_⟩
  intro o f x q s y oracle args heap ex
  obtain ⟨z,h,g⟩ := Option.bind_eq_some_iff.mp ex
  obtain ⟨u,r,hu,ku,rfl⟩ := one oracle args heap h
  obtain ⟨t,w,ht,kt,e⟩ := two oracle (Query.keep args ku) (hu.trans heap) g
  exact ⟨_,(Routine.seq_runs _ r w).mono le_rfl (max_le le_rfl r.output_size),
    ht.trans hu,kt.trans ku,e⟩

theorem Sim.branch (hi : i ≠ rKey) (hj : j ≠ rKey) (ha : Sim a) (hb : Sim b) :
    Sim (.ifEq i j a b) := by
  intro wall
  obtain ⟨A,m,one⟩ := ha wall
  obtain ⟨B,n,two⟩ := hb wall
  refine ⟨ifEq (cell i) (cell j) A B,max m n+1,?_⟩
  intro o f x q s y oracle args heap ex
  simp only [Step.exec,image_get hi,image_get hj] at ex
  split at ex
  · obtain ⟨u,r,h⟩ := one oracle args heap ex
    exact ⟨_,(ifEq_true (by assumption) r).mono (by omega) (by simp),h⟩
  obtain ⟨u,r,h⟩ := two oracle args heap ex
  exact ⟨_,(ifEq_false (by assumption) r).mono (by omega) (by simp),h⟩

theorem Sim.assoc (h : Sim (.seq (.seq p a) b)) : Sim (.seq p (.seq a b)) := by
  intro wall
  obtain ⟨c,k,run⟩ := h wall
  refine ⟨c,k,?_⟩
  intro o f x q s y oracle args heap ex
  apply run oracle args heap
  simpa only [Step.exec,Option.bind_assoc] using ex

/-- Port 27 in the saved bank is reserved for the race, so use a fresh zero in
the low bank after the polynomial. -/
def examine (wall : Bool) (i j : Fin R) : Program := .seq (port 27)
  ((Step.seq (.read (cell i) payloadField (port 0)) (.read (cell i) lowField (cell j))).toRoutine
    (port 27)) (.seq (port 27) (compareAt wall) ((Step.clear (port 15)).toRoutine (port 27)))

theorem examine_runs {o f : Rows} {x k : ℝ} {wall : Bool} {n : ℕ} {row : Record}
    (oracle : Oracle wall o f x q) (args : q.loaded s) (heap : s.heap = o ∪ f)
    (hj : j ≠ rKey) (e : s.reg (cell i) = .ptr n) (lk : o.lookup n = some row)
    (val : row lowField = .scalar k) :
    ∃ t, (examine wall i j).Runs s t (cmpFee wall+6) s.size ∧ t.heap = s.heap ∧
      bankRegs t = bankRegs s ∧ image x t = Function.update (image x s) j (.scalar k) ∧
      (t.reg (port 14) = t.reg (port 15) ↔ x < k) := by
  obtain ⟨v,pay,loc,ans,ne⟩ := oracle.answer _ _ _ lk val
  let u := (s.put (port 0) (.ptr v.addr)).put (cell j) (.scalar k)
  have rd : s.heap.lookup n = some row := by rw [heap];exact lookup_union_owned lk
  unfold cell at e
  have prep : ((Step.seq (.read (cell i) payloadField (port 0))
      (.read (cell i) lowField (cell j))).toRoutine (port 27)).Runs s u 3 s.size :=
    (Step.sound _ _ (by simp [Step.exec,u,Store.put,cell,apart,e,rd,pay,val])).1
  have ku : bankRegs u = bankRegs s := by
    unfold u;rw [keep_put]
    funext a;exact Function.update_of_ne (apart _ _) ..
  have pivot : (low u).reg 0 = .ptr v.addr := Function.update_of_ne (Fusion.separate _ _) ..
  obtain ⟨y,go,hy,ky,bit⟩ := compareTaggedAt_runs wall pivot loc (Query.keep args ku) oracle.ready
    (included heap oracle.sep)
  let t := y.put (port 15) .nil
  have fin : ((Step.clear (port 15)).toRoutine (port 27)).Runs y t 1 y.size := (Step.sound _ _ rfl).1
  have sz : y.size = s.size := congrArg (fun h : Rows => h.keys.card) hy
  refine ⟨_,(Routine.seq_runs _ prep (Routine.seq_runs _ go fin)).mono (by omega)
    (max_le le_rfl (max_le le_rfl sz.le)),hy,?_,?_,?_⟩
  · funext a;exact (Function.update_of_ne (apart _ _) ..).trans ((congrFun ky (laneReg a)).trans (congrFun ku a))
  · have sy : saved t = saved u := by
      funext a;exact (Function.update_of_ne (apart _ _) ..).trans (congrFun ky a)
    have aux : image x t = image x u := congrArg (fun r : Fin R_core → Word => Function.update
      (fun a => r (index a)) rKey (Word.scalar x)) sy
    rw [aux];unfold u;rw [image_put hj]
    congr 1;unfold image;congr 1;funext a;exact Function.update_of_ne (apart _ _) ..
  change y.reg (port 14) = .nil ↔ _
  rw [←Fusion.reg_low,bit]
  cases h : test wall q v <;> simp [h,Shadow.bit] at ans ⊢ <;> grind

end DCH.Unified.Merger.ColumnRay.Exact
