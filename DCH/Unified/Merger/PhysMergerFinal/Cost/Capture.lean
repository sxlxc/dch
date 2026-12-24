module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Read
import Mathlib.Tactic

/-! The captured words identify a bounded collection of old face records.
No owner row is needed after the prepass. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath Extract
open FingerTree24Mut (Step)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {a : Anchors} {lo hi : Loc} {b : Bool} {s t : Bank}
  {I : Inputs} {K : Finset Point} {u : Name}
  {o : OwnerRec} {j : Fin 6} {js : List (Fin 6)}

def readOwner (j : Fin 6) : Step 32 10 := .ifEq (slot j 3) 4 .skip (.seqList [
    .read (slot j 3) 0 (slot j 0),.read (slot j 3) 1 (slot j 1),
    .read (slot j 3) 2 (slot j 2),.read (slot j 3) 3 (slot j 3)])

def readAll : List (Fin 6) → Step 32 10
  | [] => .skip
  | j::js => .seq (readOwner j) (readAll js)

def Encodes (w : Words) (j : Fin 6) (o : OwnerRec) :=
  w (slot j 0) = .ptr o.left.node ∧ w (slot j 1) = .ptr o.right.node ∧
  w (slot j 2) = .ptr o.leftSrc.node ∧ w (slot j 3) = .ptr o.rightSrc.node

structure Recorded (w : Words) (x : Data) (lo p hi : Loc) : Prop where
  nodes : Nodes w lo p hi
  valid : ∀ j, w (slot j 3) = .nil ∨ ∃ o ∈ damageOwners x lo p hi, Encodes w j o
  covers : ∀ o ∈ damageOwners x lo p hi, ∃ j, Encodes w j o

theorem readOwner_exec (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (sp : Split s.heap h f) (zero : s.reg 4 = .nil)
    (m : o ∈ DisjointCoreFront.owners x) (ptr : s.reg (slot j 3) = .ptr o.addr) :
    ∃ t, (readOwner j).exec s = some t ∧ t.heap = s.heap ∧ Encodes t.reg j o ∧
      ∀ i, (∀ k, i ≠ slot j k) → t.reg i = s.reg i := by
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp m
  obtain ⟨_,old,_⟩ := owner_access live.graph mz own
  have rd := ViewPlacement.internal live.graph live.placed
    (.inr (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids,own]⟩)) old
  obtain ⟨r,lk,e⟩ := ov.read rd
  let t := (((s.put (slot j 0) (r 0)).put (slot j 1) (r 1)).put (slot j 2) (r 2)).put (slot j 3) (r 3)
  have inj : Function.Injective (slot j) := by
    intro a b h; apply Fin.ext; have eq := congrArg Fin.val h; simp only [slot] at eq;omega
  refine ⟨t,Step.exec_ifEq_false (by rw [zero,ptr];simp) ?_,rfl,?_,?_⟩
  · simp +decide [Step.seqList,Step.exec,Store.put,inj.eq_iff,ptr,sp.read lk,t]
  · simp +decide [t,Encodes,Store.put,inj.eq_iff,e 0 (by decide),e 1 (by decide),
      e 2 (by decide),e 3 (by decide),ownerRow]
  intro i diff
  simp [t,Store.put,diff]

theorem readAll_exec (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (sp : Split s.heap h f) (zero : s.reg 4 = .nil)
    (nd : js.Nodup)
    (args : ∀ j ∈ js, s.reg (slot j 3) = .nil ∨ ∃ o ∈ damageOwners x lo a.pivot hi,
      s.reg (slot j 3) = .ptr o.addr) :
    ∃ t, (readAll js).exec s = some t ∧ t.heap = s.heap ∧
      (∀ i, (∀ j ∈ js, ∀ k, i ≠ slot j k) → t.reg i = s.reg i) ∧
      ∀ j ∈ js, (s.reg (slot j 3) = .nil ∧ t.reg (slot j 3) = .nil) ∨
        ∃ o ∈ damageOwners x lo a.pivot hi, s.reg (slot j 3) = .ptr o.addr ∧ Encodes t.reg j o := by
  induction js generalizing s with
  | nil => exact ⟨s,rfl,rfl,fun _ _ => rfl,by simp⟩
  | cons j js ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨u,ev,hp,keep,word⟩ : ∃ u, (readOwner j).exec s = some u ∧ u.heap = s.heap ∧
        (∀ i, (∀ k, i ≠ slot j k) → u.reg i = s.reg i) ∧
        ((s.reg (slot j 3) = .nil ∧ u.reg (slot j 3) = .nil) ∨
        ∃ o ∈ damageOwners x lo a.pivot hi, s.reg (slot j 3) = .ptr o.addr ∧ Encodes u.reg j o) := by
      rcases args j List.mem_cons_self with nil|⟨o,m,ptr⟩
      · exact ⟨s,Step.exec_ifEq_true (nil.trans zero.symm) (Step.exec_skip _),rfl,fun _ _ => rfl,.inl ⟨nil,nil⟩⟩
      obtain ⟨u,ev,hp,key,keep⟩ := readOwner_exec live ov sp zero (owners_mem m) ptr
      exact ⟨u,ev,hp,keep,.inr ⟨o,m,ptr,key⟩⟩
    have ne (i) (m : i ∈ js) (k l) : slot i k ≠ slot j l := by
      have : i ≠ j := fun e => no (e ▸ m)
      intro eq
      have e := congrArg Fin.val eq
      simp only [slot] at e
      omega
    have rest (i) (m : i ∈ js) : u.reg (slot i 3) = s.reg (slot i 3) := keep _ (ne i m 3)
    obtain ⟨t,go,e,stable,ws⟩ := ih (s:=u) (hp.symm ▸ sp)
      ((keep _ (fun k => by simp [slot,Fin.ext_iff];omega)).trans zero) nd
      (fun i m => by rw [rest i m];exact args i (.tail _ m))
    refine ⟨t,Step.exec_seq ev go,e.trans hp,fun i off => (stable i (fun j m => off j (.tail _ m))).trans
      (keep _ (off j List.mem_cons_self)),?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|n
    · have here (k) := stable (slot i k) (fun j m l => (ne j m l k).symm)
      simpa only [Encodes,here] using word
    rw [←rest _ n];exact ws _ n

def captureStep : Step 32 10 := .seq prep (readAll (List.finRange 6))
def capture : Routine 32 10 := captureStep.toRoutine 4

theorem capture_exec (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (logic : Logical x I K u) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (sp : Split s.heap h f) (ptr : s.reg 0 = .ptr a.pivot.addr) :
    ∃ t, captureStep.exec s = some t ∧ t.heap = s.heap ∧ Recorded t.reg x lo a.pivot hi := by
  obtain ⟨u,ev,hp,nodes,valid,all⟩ := prep_exec live ov near sp ptr
  obtain ⟨t,run,eq,keep,each⟩ := readAll_exec (s:=u) live ov (hp.symm ▸ sp) nodes.zero
    (List.nodup_finRange 6) (fun j _ => valid j)
  have small (k : Fin 32) (lt : k.val < 8) := keep k (fun j _ l => by simp [slot,Fin.ext_iff];omega)
  refine ⟨t,Step.exec_seq ev run,
    eq.trans hp,⟨(small _ (by decide)).trans nodes.center,(small _ (by decide)).trans nodes.left,
    (small _ (by decide)).trans nodes.right,(small _ (by decide)).trans nodes.zero⟩,?_,?_⟩
  · intro j
    rcases each j (by simp) with e|⟨o,m,_,w⟩
    · exact .inl e.2
    exact .inr ⟨_,m,w⟩
  intro o m
  obtain ⟨j,ptr⟩ := all _ m
  rcases each j (by simp) with e|⟨v,mv,key,w⟩
  · rw [e.1] at ptr;contradiction
  obtain rfl := owner_injective live.graph logic (owners_mem m) (owners_mem mv)
    (Word.ptr.inj (ptr.symm.trans key))
  exact ⟨j,w⟩

theorem capture_runs (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (logic : Logical x I K u) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (sp : Split s.heap h f) (ptr : s.reg 0 = .ptr a.pivot.addr) :
    ∃ t, capture.Runs s t 200 s.size ∧ t.heap = s.heap ∧ Recorded t.reg x lo a.pivot hi := by
  obtain ⟨t,ev,hp,record⟩ := capture_exec live ov logic near sp ptr
  exact ⟨t,(Step.sound _ 4 ev).1.mono (by decide) le_rfl,hp,record⟩

end DCH.Unified.Merger.PhysMergerFinal.Cost
