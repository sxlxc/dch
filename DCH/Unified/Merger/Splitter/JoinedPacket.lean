module
public import DCH.Unified.Merger.Splitter.FullBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

variable {xs ys zs : List Item} {a b f g h : Rows} {s : Mem}

theorem below (p : Packet f ys g) {i : ℕ} (m : i ∈ f) : i ∈ g := by
  induction p with
  | nil => exact m
  | cons _ _ _ _ _ _ ih => exact Finmap.mem_insert.mpr (.inr ih)

theorem under (p : Packet f ys g) {i : ℕ} (away : i ∉ g) (r : Record) :
    Packet (f.insert i r) ys (g.insert i r) := by
  induction p with
  | nil => exact .nil
  | @cons j _ _ _ _ fresh key pay next safe ih =>
    have ne : i ≠ j.addr := fun e => away (Finmap.mem_insert.mpr (.inl e))
    rw [Finmap.insert_insert_of_ne _ ne.symm]
    exact .cons (ih (fun m => away (Finmap.mem_insert.mpr (.inr m))))
      (fun m => (Finmap.mem_insert.mp m).elim ne.symm fresh) key pay next safe

theorem peel (p : Packet (a ∪ f) ys g) (d : a.Disjoint f) :
    ∃ u, Packet f ys u ∧ a.Disjoint u ∧ g = a ∪ u := by
  induction p with
  | nil => exact ⟨_,.nil,d,rfl⟩
  | @cons i _ g r _ fresh key pay next safe ih =>
    obtain ⟨u,pkt,dis,rfl⟩ := ih
    have na : i.addr ∉ a := fun m => fresh (Finmap.mem_union.mpr (.inl m))
    have nu : i.addr ∉ u := fun m => fresh (Finmap.mem_union.mpr (.inr m))
    have du := Finmap.Disjoint.symm _ _ (rows_disjoint_insert_left
      (row:=r) (Finmap.Disjoint.symm _ _ dis) na)
    exact ⟨_,.cons pkt nu key pay next safe,du,by
      rw [Finmap.union_comm_of_disjoint dis,Finmap.insert_union,Finmap.union_comm_of_disjoint du]⟩

def reverseStep : Micro := .seqList [.read 31 nextField 6,.write 31 nextField 30,
  .copy 31 30,.copy 6 31]
def revLoop : Code := repeatWhileNeq 31 27 27 (reverseStep.toRoutine 27)

theorem reverse_runs (p : Packet g ys h) (acc : Packet f zs g) (heap : s.heap = h)
    (cur : s.reg 31 = firstPtr ys) (dst : s.reg 30 = firstPtr zs) (z : s.reg 27 = .nil) :
    ∃ t, revLoop.Runs s t (9*ys.length+1) s.size ∧ Packet f (ys.reverse ++ zs) t.heap ∧
      t.reg 30 = firstPtr (ys.reverse ++ zs) ∧ ∀ i : Fin 32, i ≠ 6 → i.val < 30 → t.reg i = s.reg i := by
  induction ys generalizing s zs g h with
  | nil =>
    cases p
    refine ⟨s,?_,by simpa [heap] using acc,by simpa using dst,fun _ _ _ => rfl⟩
    exact whileNeq_done (cur.trans z.symm)
  | cons i ys ih =>
    let accHeap := g
    cases p with
    | @cons _ _ g r tail fresh key pay next safe =>
      let row := Function.update r nextField (firstPtr zs)
      let u : Mem := ⟨(((s.put 6 (firstPtr ys)).put 30 (.ptr i.addr)).put 31 (firstPtr ys)).reg,
        g.insert i.addr row⟩
      have ptr : s.reg 31 = .ptr i.addr := cur
      have step : (reverseStep.toRoutine 27).Runs s u 7 s.size := by
        refine (Step.sound _ _ ?_).1
        simp +decide [reverseStep,Step.seqList,Step.exec,Store.put,ptr,heap,next,dst,u,show Function.update r nextField (firstPtr zs) = row from rfl]
      have front : Packet f (i::zs) (accHeap.insert i.addr row) :=
        .cons acc (fun m => fresh (below tail m)) (by simpa [row,Function.update_of_ne (by decide : lowField ≠ nextField)] using key)
          (by simpa [row,Function.update_of_ne (by decide : payloadField ≠ nextField)] using pay) (by simp [row])
          (by
            intro j k hit
            by_cases e : j = nextField
            · exact .inl e
            rw [show row j = r j from Function.update_of_ne e _ _] at hit
            exact safe j k hit)
      have keep (j : Fin 32) (ne : j ≠ 6) (lt : j.val < 30) : u.reg j = s.reg j := by
        simp [u,Store.put,ne,Function.update_of_ne (show j ≠ 31 by omega),
          Function.update_of_ne (show j ≠ 30 by omega)]
      obtain ⟨t,run,pkt,head,stable⟩ := ih (under tail fresh row)
        front (s:=u) rfl (by simp [u,Store.put]) (by simp +decide [u,Store.put,firstPtr,optPtr])
        ((keep 27 (by decide) (by decide)).trans z)
      have := step.output_size
      refine ⟨t,(whileNeq_step (by simp [ptr,z] : s.reg 31 ≠ s.reg 27) step run).mono
        (by rw [List.length_cons];omega) (by omega),by simpa using pkt,by simpa using head,?_⟩
      exact fun j n l => (stable j n l).trans (keep j n l)

def sweepStep : Micro := .seqList [.read 31 nextField 30,.free 31,.copy 30 31]
def sweep : Code := repeatWhileNeq 31 27 27 (sweepStep.toRoutine 27)

theorem sweep_runs (p : Packet f ys g) (heap : s.heap = g) (cur : s.reg 31 = firstPtr ys)
    (z : s.reg 27 = .nil) :
    ∃ t, sweep.Runs s t (7*ys.length+1) s.size ∧ t.heap = f ∧
      ∀ j : Fin 32, j.val < 30 → t.reg j = s.reg j := by
  induction p generalizing s with
  | nil => exact ⟨s,whileNeq_done (cur.trans z.symm),heap,fun _ _ => rfl⟩
  | @cons i ys g r _ fresh _ _ next _ ih =>
    let u : Mem := ⟨((s.put 30 (firstPtr ys)).put 31 (firstPtr ys)).reg,g⟩
    have ptr : s.reg 31 = .ptr i.addr := cur
    have del : (g.insert i.addr r).erase i.addr = g := by
      apply Finmap.ext_lookup
      intro j
      by_cases e : j = i.addr
      · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr fresh]
      rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
    have step : (sweepStep.toRoutine 27).Runs s u 5 s.size := by
      refine (Step.sound _ _ ?_).1
      simp +decide [sweepStep,Step.seqList,Step.exec,Store.put,ptr,heap,next,u,del]
    have keep (j : Fin 32) (lt : j.val < 30) : u.reg j = s.reg j := by
      simp [u,Store.put,Function.update_of_ne (show j ≠ 31 by omega),
        Function.update_of_ne (show j ≠ 30 by omega)]
    obtain ⟨t,run,out,stable⟩ := ih (s:=u) rfl (by simp [u,Store.put]) ((keep 27 (by decide)).trans z)
    have := step.output_size
    exact ⟨t,(whileNeq_step (by simp [ptr,z] : s.reg 31 ≠ s.reg 27) step run).mono
      (by rw [List.length_cons];omega) (by omega),out,fun j l => (stable j l).trans (keep j l)⟩

end DCH.Unified.Merger.Splitter.Full
