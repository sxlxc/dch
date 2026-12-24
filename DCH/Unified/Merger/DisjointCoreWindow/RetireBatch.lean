module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireLog
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

def bringHeader (j : Fin 6) : Step 35 10 := .seq (.copy (headerPort j) 0) (.clear 8)
def retireOne (j : Fin 6) : Routine 35 10 :=
  .seq 8 ((bringHeader j).toRoutine 8) ((releaseCurrent.toRoutine 8).bank 19)

def retireBatch : List (Fin 6) → Routine 35 10
  | [] => .skip _ _
  | j :: js => .seq 8 (retireOne j) (retireBatch js)

def targets (refs : Fin 6 → Word) (js : List (Fin 6)) :=
  js.toFinset.biUnion fun j => addressSet (refs j)

variable {x : Data} {r : ℕ} {h g f k : Heap} {a tab : IncidentTable}
  {dead : Finset ℕ} {s : Wide} {js : List (Fin 6)}

theorem retireOne_runs (live : LiveGraph x r h g a)
    (log : ReleaseLog x g a ∅ k tab dead) (sp : Split s.heap k f) (j : Fin 6)
    {w : Word} (entry : OwnerHeader x w (s.reg (headerPort j))) :
    ∃ t k' tab', (retireOne j).Runs s t 43 s.size ∧ Split t.heap k' f ∧
      ReleaseLog x g a ∅ k' tab' (dead ∪ addressSet w) ∧ bank t = bank s := by
  let v := (s.put 0 (s.reg (headerPort j))).put 8 .nil
  have first : ((bringHeader j).toRoutine 8).Runs s v 3 s.size := (Step.sound _ _ rfl).1
  obtain ⟨q,k',tab',second,part,step⟩ :=
    releaseCurrent_runs (s:=v.base (R:=16) (K:=19)) live log sp entry rfl
  have call := (releaseCurrent.toRoutine 8).bank_runs (bank v) second
  unfold DisjointCoreFront.bank at call
  rw [Store.extend_base] at call
  refine ⟨_,k',tab',(Routine.seq_runs 8 first call).mono le_rfl (max_le le_rfl le_rfl),
    part,step,?_⟩
  funext i
  change (q.extend (bank v)).reg (Fin.natAdd 16 i) = _
  simp only [Store.extend,Fin.addCases_right]
  change v.reg (Fin.natAdd 16 i) = s.reg (Fin.natAdd 16 i)
  fin_cases i <;> rfl

theorem retireBatch_runs (live : LiveGraph x r h g a)
    (log : ReleaseLog x g a ∅ k tab dead) (sp : Split s.heap k f)
    (refs : Fin 6 → Word) (entries : ∀ j ∈ js, OwnerHeader x (refs j) (s.reg (headerPort j))) :
    ∃ t k' tab', (retireBatch js).Runs s t (44*js.length) s.size ∧ Split t.heap k' f ∧
      ReleaseLog x g a ∅ k' tab' (dead ∪ targets refs js) ∧ bank t = bank s := by
  induction js generalizing s dead tab k with
  | nil => exact ⟨_,_,_,Routine.skip_runs s,sp,by simpa [targets] using log,rfl⟩
  | cons j js ih =>
    obtain ⟨v,_,_,one,part,next,keep⟩ := retireOne_runs live log sp j (entries j List.mem_cons_self)
    have same (i : Fin 6) : v.reg (headerPort i) = s.reg (headerPort i) := by
      have eq := congrFun keep (⟨8+i.val,by omega⟩ : Fin 19)
      fin_cases i <;> exact eq
    obtain ⟨t,k',tab',two,split,last,save⟩ := ih next part (fun i m => by
      rw [same];exact entries i (.tail _ m))
    refine ⟨t,k',tab',(Routine.seq_runs 8 one two).mono (by simp;omega)
      (max_le le_rfl one.output_size),split,?_,save.trans keep⟩
    rw [targets,List.toFinset_cons,Finset.biUnion_insert,← Finset.union_assoc]
    exact last

theorem portTargets (s : Wide) :
    targets (fun j => s.reg (ownerPort j)) ports = damageAddresses s := by
  ext i
  have ptr (w : Word) : i ∈ addressSet w ↔ w = Word.ptr i := by
    cases w <;> simp [addressSet,eq_comm]
  simp only [targets,Finset.mem_biUnion,List.mem_toFinset,ptr,← port_mem,ownerWords,List.mem_map]

def retireDamagedRoutine : Routine R_win 10 := ((retireBatch ports).bank 89).bank spare

theorem retireDamagedRoutine_runs {s : Store R_win 10} {lo v hi : Loc}
    (live : LiveGraph x r h g a) (sp : Split s.heap g f) (data : DamageRead x lo v hi (mainBank s)) :
    ∃ t k tab, retireDamagedRoutine.Runs s t 264 s.size ∧ Split t.heap k f ∧
      ReleaseLog x g a ∅ k tab ((damageOwners x lo v hi).image OwnerRec.addr) ∧
      k.keys = g.keys \ (damageOwners x lo v hi).image OwnerRec.addr ∧
      bank (mainBank t) = bank (mainBank s) ∧ (detailBank t).reg = (detailBank s).reg := by
  obtain ⟨v',k,tab,go,part,log,keep⟩ := retireBatch_runs (s:=mainBank s) (js:=ports) live
    .start sp (fun j => (mainBank s).reg (ownerPort j)) (fun j _ => data.headers j)
  rw [Finset.empty_union,portTargets,data.image] at log
  let extra := (detailBank s).reg
  have run := (retireBatch ports).bank_runs extra go
  rw [show (mainBank s).extend extra = windowBank s from Store.extend_base (R:=35) (K:=89) _] at run
  let ext := s.extra (R:=124) (K:=spare)
  have call := ((retireBatch ports).bank 89).bank_runs ext run
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  refine ⟨_,k,tab,call,part,log,log.keys,?_,?_⟩
  · unfold mainBank leftStore windowBank
    rw [Store.base_extend,Store.base_extend];exact keep
  unfold detailBank rightStore windowBank
  rw [Store.base_extend]
  funext i
  exact MergerBands.Banks.right_reg v'.reg extra v'.heap i

end DCH.Unified.Merger.DisjointCoreWindow
