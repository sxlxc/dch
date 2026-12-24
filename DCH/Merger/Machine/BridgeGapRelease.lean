module

public import DCH.Merger.Machine.BridgeGapTransaction
public import DCH.Merger.Machine.BridgeRayBatch
public import DCH.Merger.Machine.BridgeBypassRelease

/-! Run the horizontal-gap case and free precisely the temporary bypass
rows. The original four captured heads are restored across the gap call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay Capture RayScan
open scoped Classical

def gapCall (f : Fin 9) : Routine (R+R) F := .seq (low 5) ((restoreHeads.code 5).bank R) (GapBinding.dispatch f)
def finish (f : Fin 9) : Routine Width F := .seq 5 (Caller.scopedCall (gapCall f) (low 5)) ((((releaseGroups ports4).bank R).bank (R+R)))
def finishToll (f : Fin 9) := Caller.allowance (R+R) F+restoreHeads.cost+1+GapBinding.fixedTime f+1+121

def GapResult (W : Context) (I J : Inputs) (post : List Point) (h k : Storage) (job : Option ExecutedSearch) :=
  (∀w∈job,gapPartner J w.finish ∧ Launched J W.bank w ∧ Needed I J post w.finish ∧ read k (W.loc w.finish.2) 5=some (.ptr (W.loc w.finish.1))) ∧
  ((∀e,¬gapPartner J e) → k=h ∧ job=none) ∧
  ∀e,gapPartner J e → (job.isSome ↔ Needed I J post e) ∧
    ∃g a b,(W.xs g).getLast?=some a ∧ (W.xs (!g)).head?=some b ∧ a.point.1<b.point.1 ∧
    (if job.isSome ∨ W.fs++W.bs≠[] then GapBinding.Updated J h k W.loc W.room e g a b job.isSome (W.xs g) (W.xs (!g)) else k=h ∧ gapPartner I e)

theorem gap_frame {W I J post h k job} (v : GapResult W I J post h k job) : k.keys=h.keys ∧
    ∀j f,(∀e,gapPartner J e → (j≠W.room e.1 true ∧ j≠W.room e.2 false ∨ f≠0 ∧ f≠1 ∧ f≠2) ∧
      (j≠W.loc e.2 ∨ f≠5)) → read k j f=read h j f := by
  by_cases present : ∃e,gapPartner J e
  · obtain ⟨e,ge⟩ := present
    obtain ⟨_,_,a,b,_,_,_,result⟩ := v.2.2 e ge
    split at result
    · obtain ⟨x,y,_,_,_,_,_,_,write⟩ := result.slots
      rw [write]
      constructor
      · cases job.isSome <;> simp [Data.paint_keys,Data.reface_keys,set_keys]
      · intro j f safe
        obtain ⟨holes,link⟩ := safe e ge
        cases job.isSome <;> simp only [Bool.false_eq_true,ite_false,ite_true,Data.paint,Data.reface] <;>
          repeat' rw [CrossingRoute.outside_write (by tauto)]
    · obtain rfl := result.1;exact ⟨rfl,fun _ _ _ => rfl⟩
  · obtain rfl := (v.2.1 (not_exists.mp present)).1;exact ⟨rfl,fun _ _ _ => rfl⟩

theorem finish_run {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points) (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    (W : Context) (s : Mem) (inner : Reg→Word) (outer : Fin (R+R)→Word)
    (v : Prepared W I (I.replace d p L) p s) (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (ids : List ℕ) (all_ : (bankIds W.bank).Perm ids) (small : ids.length≤4) (once : ids.Nodup)
    (separate : ∀g f,∀i∈groupIds (W.bank g) f,∀x∈upperVertices (I.replace d p L).points,∀a,i≠W.room x a) :
    let J := I.replace d p L
    ∃(t : Mem) (beforeFree : Storage) (hi : Reg→Word) (tmp : Fin (R+R)→Word) (job : Option ExecutedSearch),
      (finish W.link).Runs ((s.extend inner).extend outer) ((t.extend hi).extend tmp) (finishToll W.link+gapTime job) s.size ∧
      GapResult W I J post s.heap beforeFree job ∧ t.heap=eraseAll beforeFree ids ∧ t.heap.keys=s.heap.keys \ ids.toFinset ∧
      (∀g f,t.reg (headReg g f)=.nil) ∧ ∀k : Reg,k∉[24,25,26,27,32] → t.reg k=s.reg k := by
  let J := I.replace d p L
  obtain ⟨fw,bw,lo,hi,nil_,zero⟩ := v.words
  let m := (s.put 20 (s.reg 42)).put 21 (s.reg 46)
  have cp : restoreHeads.exec s=some m := rfl
  have sc := v.scene.copy (v:=m) rfl (fun g => by cases g <;> rfl) (fun g f => by cases g <;> cases f <;> rfl)
  obtain ⟨u,job,call,launch,none_,effects⟩ := GapBinding.full_gap ok legal gone cut oldGP newGP ex ex' m W.xs W.roots W.bank W.loc W.room
    sc v.contacts W.oldCell v.public_ W.fs W.bs W.link v.retired fw bw nil_ zero W.lo W.hi lg rg lo hi v.lo v.hi inner
  have gap : GapResult W I J post s.heap u.heap job := ⟨launch,none_,effects⟩
  obtain ⟨keys,fr⟩ := gap_frame gap
  have full := Routine.seq_runs (low 5) ((restoreHeads.code 5).bank_runs inner (Script.sound _ 5 cp).1) call
  have saved := Caller.scoped_run (gapCall W.link) (low 5) outer full
  let k : Mem := ⟨s.reg,u.heap⟩
  have old : BankRep s W.bank := ⟨fun g f => (v.scene.saved g).rows f,fun g f => (v.scene.saved g).heads f⟩
  have base := releaseReady old
  have live : ReleaseReady k W.bank := ⟨fun g f => (base.links g f).copy (fun i m => fr i 2 (fun e ge =>
      ⟨.inl ⟨separate g f i m _ ge.1.1 true,separate g f i m _ ge.1.2.1 false⟩,.inr (by decide)⟩)),base.heads⟩
  obtain ⟨t,free,heap,keys',clear_,regs⟩ := release_lists k W.bank ids all_ small once live nil_
  have drop := ((releaseGroups ports4).bank R).bank_runs (s.extend inner).reg ((releaseGroups ports4).bank_runs inner free)
  have run := Routine.seq_runs (5 : Fin Width) saved drop
  have sz : k.size=s.size := congrArg Finset.card keys
  exact ⟨t,u.heap,inner,(s.extend inner).reg,job,run.mono (by dsimp only [finishToll];omega) (by change max (max s.size s.size) k.size≤_;simp [sz]),gap,
    heap,keys'.trans (congrArg (fun h : Finset ℕ => h \ ids.toFinset) keys),clear_,regs⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch
