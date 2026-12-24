module
public import DCH.Unified.Merger.TwoPhaseEngine.Stage2Prepare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open FingerTree24Mut (Step)
open WindowQueue

def saveOrder : List (Fin 32) → Splitter.Micro
  | [] => .skip
  | i::is => .seq (.copy 1 i) (.seq (.ifEq 1 0 .skip (.read 1 9 1)) (saveOrder is))

private theorem save_exec {t : Splitter.Mem} {js : List (Fin 32)} {zs : List SiteData}
    (ports : ∀ i ∈ js, 5 ≤ i.val ∧ i.val < 30) (nd : js.Nodup)
    (small : zs.length ≤ js.length) (rows : WindowQueue.Rows t.heap zs)
    (zero : t.reg 0 = .nil) (head : t.reg 1 = front (zs.map SiteData.addr)) :
    ∃ u, (saveOrder js).exec t = some u ∧ u.heap = t.heap ∧
      Loaded u js (zs.map SiteData.addr) ∧
      ∀ i, i ∉ js → i ≠ 1 → u.reg i = t.reg i := by
  induction js generalizing t zs with
  | nil =>
    have eq : zs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)
    subst zs
    exact ⟨t,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨off,uniq⟩ := List.nodup_cons.mp nd
    obtain ⟨lo,_⟩ := ports j List.mem_cons_self
    have high := fun i m => ports i (List.mem_cons_of_mem j m)
    have j0 : (0 : Fin 32) ≠ j := by omega
    have j1 : (1 : Fin 32) ≠ j := by omega
    let v := t.put j (t.reg 1)
    have nil : v.reg 0 = .nil := (Function.update_of_ne j0 ..).trans zero
    have ptr : v.reg 1 = front (zs.map SiteData.addr) := (Function.update_of_ne j1 ..).trans head
    cases zs with
    | nil =>
      obtain ⟨u,go,hp,load,keep⟩ := ih (t:=v) high uniq (Nat.zero_le _) rows nil ptr
      have atj := keep j off j1.symm
      refine ⟨_,?_,hp,?_,?_⟩
      · rw [saveOrder];apply Step.exec_seq (Step.exec_copy ..)
        change ((Step.seq _ _ : Splitter.Micro).exec v) = _
        simp [Step.exec,nil,ptr,go,front,DCH.Unified.JoinDelete.optPtr]
      · simp [Loaded,List.replicate_succ] at load ⊢
        exact ⟨atj.trans (by simp [v,Store.put,head,front,DCH.Unified.JoinDelete.optPtr]),load⟩
      intro i m n
      exact (keep i (fun h => m (.tail _ h)) n).trans
        (Function.update_of_ne (fun e => m (List.mem_cons.mpr (.inl e))) ..)
    | cons z zs =>
      obtain ⟨⟨_,_,lk,_⟩,tail⟩ := rows
      change v.reg 1 = .ptr z.addr at ptr
      let w := v.put 1 (front (zs.map SiteData.addr))
      have zero' : w.reg 0 = .nil := by simp [w,Store.put,nil]
      obtain ⟨u,go,hp,load,keep⟩ := ih (t:=w) high uniq (by simpa using small) tail zero' rfl
      have atj := keep j off j1.symm
      refine ⟨_,?_,hp,?_,?_⟩
      · rw [saveOrder];apply Step.exec_seq (Step.exec_copy ..)
        change ((Step.seq _ _ : Splitter.Micro).exec v) = _
        simp [Step.exec,nil,ptr,show v.heap = t.heap from rfl,lk]
        exact go
      · simp only [Loaded,List.map_cons,List.cons_append,List.length_cons,
          Nat.succ_sub_succ_eq_sub,List.cons.injEq]
        exact ⟨atj.trans ((Function.update_of_ne j1.symm ..).trans
          (by simp [v,Store.put,head,front,DCH.Unified.JoinDelete.optPtr])),load⟩
      intro i m n
      exact (keep i (fun h => m (.tail _ h)) n).trans ((Function.update_of_ne n ..).trans
        (Function.update_of_ne (fun e => m (List.mem_cons.mpr (.inl e))) ..))

def saveRoutine : Machine := embed ((Step.seq (.clear 0) (saveOrder headerPorts)).toRoutine 2)

theorem EngineInput.save_runs (e : EngineInput τ scan) :
    ∃ u, saveRoutine.Runs e.state u 150 e.state.size ∧ u.heap = e.state.heap ∧
      Loaded (low u) headerPorts e.toSlab.ids ∧ saved u = saved e.state := by
  let t := (low e.state).put 0 .nil
  have ptr : t.reg 1 = front e.toSlab.ids := by simp [t,Store.put,e.head,Slab.ids]
  obtain ⟨v,ev,hp,load,_⟩ := save_exec (t:=t) (js:=headerPorts) (zs:=e.toSlab.sites)
    (by decide) (by decide) (by simpa [Slab.sites,headerPorts] using e.small) e.queue rfl ptr
  have go := (Step.sound (.seq (.clear 0) (saveOrder headerPorts)) 2
    (show Step.exec _ (low e.state) = some v from Step.exec_seq (Step.exec_clear ..) ev)).1
  obtain ⟨u,run,out,keep⟩ := embed_runs go
  exact ⟨u,run.mono (by decide) le_rfl,by change (low u).heap = _;rwa [out],
    by rw [out];exact load,keep⟩

end DCH.Unified.Merger.TwoPhaseEngine
