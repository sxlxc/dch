module

public import DCH.Parametric.NavigationRepack
import Mathlib.Tactic

/-! Allocate the durable records of a fresh split sibling. Its parent
descriptor, numeric terminal and geometric secondary header are distinct
from the resident. Both routing arenas start empty. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationResidentCreate
open PointerMachine HeapFrame Arena BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open Incremental.ResidentBase (emptyImage)
open scoped Classical

abbrev Mem := NavigationRepack.Mem
abbrev Code := Script 47 6
def prepare : Code := ops [.write 45 3 46,.write 46 2 43,.write 46 4 17,.write 43 2 45,.assignment (.copy 45 0)]
def program : Routine 47 6 := .seq 0 (blankPtr (R:=43) (F:=4) 45) (.seq 0 (blankPtr (R:=43) (F:=4) 46)
  (.seq 0 (blankPtr (R:=43) (F:=4) 43) (.seq 0 (prepare.code 0) (Parametric.SecondaryHeader.create.bank 8))))

def allocation (s : Mem) (j : Fin 47) : Mem :=
  ⟨Function.update s.reg j (.ptr (s.heap.keys.sup Nat.succ)),s.heap.insert (s.heap.keys.sup Nat.succ) (fun _=>.nil)⟩

private theorem allocation_data (s : Mem) (j : Fin 47) :
    let a := s.heap.keys.sup Nat.succ
    let t := allocation s j
    t.heap.lookup a=some (fun _=>.nil) ∧ a∉s.heap.keys ∧ t.heap.keys=insert a s.heap.keys ∧ t.size=s.size+1 ∧
    (∀ i,i≠a → t.heap.lookup i=s.heap.lookup i) := by
  let a := s.heap.keys.sup Nat.succ
  have fresh : a∉s.heap.keys := fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)
  have keys : (allocation s j).heap.keys=insert a s.heap.keys := by ext i;simp [allocation,a,Finmap.mem_keys]
  exact ⟨Finmap.lookup_insert _,fresh,keys,by change (allocation s j).heap.keys.card=_;rw [keys,Finset.card_insert_of_notMem fresh];rfl,
    fun _ ne => Finmap.lookup_insert_of_ne _ ne⟩

theorem create_runs (s : Mem) (list : Word) (head : s.reg 17=list) :
    ∃ t r d a term,program.Runs s t 30 (s.size+4) ∧ t.size=s.size+4 ∧
      NavigationRepack.Resident t.heap r d a emptyImage 0 [] [] ∧ t.reg 45=.ptr r ∧ t.reg 46=.ptr d ∧ t.reg 37=.ptr a ∧
      t.reg 40=s.reg 40 ∧ t.reg 17=list ∧ (∃hdr,t.heap.lookup d=some hdr ∧ hdr 4=list) ∧
      (∃page,t.heap.lookup r=some page ∧ page 4=.nil ∧ page 5=.nil) ∧
      t.heap.keys=insert a (insert term (insert d (insert r s.heap.keys))) ∧
      (∀i∈s.heap.keys,t.heap.lookup i=s.heap.lookup i) ∧
      (∀i∈[a,term,d,r],i∉s.heap.keys) ∧ Arena.clearedRows t.heap [a,term,d,r]=s.heap := by
  let r := s.heap.keys.sup Nat.succ
  let s₁ := allocation s 45
  let d := s₁.heap.keys.sup Nat.succ
  let s₂ := allocation s₁ 46
  let term := s₂.heap.keys.sup Nat.succ
  let s₃ := allocation s₂ 43
  obtain ⟨r₁,freeR,k₁,z₁,reg₁⟩ := allocation_data s 45
  obtain ⟨d₂,freeD,k₂,z₂,reg₂⟩ := allocation_data s₁ 46
  obtain ⟨term₃,freeT,k₃,z₃,reg₃⟩ := allocation_data s₂ 43
  change s₁.heap.lookup r=some (fun _=>Word.nil) at r₁
  change s₂.heap.lookup d=some (fun _=>Word.nil) at d₂
  change s₃.heap.lookup term=some (fun _=>Word.nil) at term₃
  change r∉s.heap.keys at freeR
  change d∉s₁.heap.keys at freeD
  change term∉s₂.heap.keys at freeT
  change s₁.heap.keys=insert r s.heap.keys at k₁
  change s₂.heap.keys=insert d s₁.heap.keys at k₂
  change s₃.heap.keys=insert term s₂.heap.keys at k₃
  change s₁.size=s.size+1 at z₁
  change s₂.size=s₁.size+1 at z₂
  change s₃.size=s₂.size+1 at z₃
  have rd : r≠d := fun eq => freeD (eq ▸ Finmap.mem_of_lookup_eq_some r₁)
  have r₂ : s₂.heap.lookup r=some (fun _=>.nil) := (reg₂ _ rd).trans r₁
  have rt : r≠term := fun eq => freeT (eq ▸ Finmap.mem_of_lookup_eq_some r₂)
  have dt : d≠term := fun eq => freeT (eq ▸ Finmap.mem_of_lookup_eq_some d₂)
  have r₃ : s₃.heap.lookup r=some (fun _=>.nil) := (reg₃ _ rt).trans r₂
  have d₃ : s₃.heap.lookup d=some (fun _=>.nil) := (reg₃ _ dt).trans d₂
  let blank : Fin 6→Word := fun _=>.nil
  let page := Function.update blank 3 (.ptr d)
  let desc := Function.update (Function.update blank 2 (.ptr term)) 4 list
  let terminal := Function.update blank 2 (.ptr r)
  let h := ((s₃.heap.insert r page).insert d desc).insert term terminal
  let b : Mem := ⟨Function.update s₃.reg 0 (.ptr r),h⟩
  have init : prepare.exec s₃=some b := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,show s₃.reg 45=.ptr r from rfl,
      show s₃.reg 46=.ptr d from rfl,show s₃.reg 43=.ptr term from rfl,show s₃.reg 17=list from head,
      r₃,d₃,term₃,Finmap.lookup_insert_of_ne _ rd.symm,Finmap.lookup_insert_of_ne _ rt.symm,
      Finmap.lookup_insert_of_ne _ dt.symm,h,b,page,terminal,desc,blank]
  have pr : h.lookup r=some page := (Finmap.lookup_insert_of_ne _ rt).trans ((Finmap.lookup_insert_of_ne _ rd).trans (Finmap.lookup_insert _))
  have dr : h.lookup d=some desc := (Finmap.lookup_insert_of_ne _ dt).trans (Finmap.lookup_insert _)
  have tr : h.lookup term=some terminal := Finmap.lookup_insert _
  have none_ (j) (n₁ : j≠r) (n₂ : j≠d) (n₃ : j≠term) : h.lookup j=s₃.heap.lookup j :=
    (Finmap.lookup_insert_of_ne _ n₃).trans ((Finmap.lookup_insert_of_ne _ n₂).trans (Finmap.lookup_insert_of_ne _ n₁))
  have bk : h.keys=s₃.heap.keys := by
    ext j
    by_cases er : j=r
    · subst j;simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some pr,Finmap.mem_of_lookup_eq_some r₃]
    by_cases ed : j=d
    · subst j;simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some dr,Finmap.mem_of_lookup_eq_some d₃]
    by_cases et : j=term
    · subst j;simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some tr,Finmap.mem_of_lookup_eq_some term₃]
    simp only [Finmap.mem_keys,← Finmap.lookup_isSome,none_ _ er ed et]
  obtain ⟨m,a,baseCall,rep,_,addr,published,free,frame,header,keys,space,untouched⟩ :=
    Parametric.SecondaryHeader.create_full_runs (b.base (R:=39) (K:=8)) (show (b.base (K:=8)).reg 0=.ptr r from rfl) pr
  let t := m.extend (b.extra (R:=39) (K:=8))
  have call := Parametric.SecondaryHeader.create.bank_runs (b.extra (R:=39) (K:=8)) baseCall
  rw [Store.extend_base] at call
  have da : d≠a := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some dr)
  have ta : term≠a := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some tr)
  have desc_ := (frame d rd.symm da).trans dr
  have term_ : t.heap.lookup term=some terminal := (frame term rt.symm ta).trans tr
  have old : Managed (F:=4) t.heap [] := ⟨by simp,by simp,by trivial⟩
  have address : NavigationRetirement.Owned t.heap a [] := ⟨old,_,header,rfl⟩
  have receipts : NavigationRetirement.Owned t.heap d [] := ⟨old,desc,desc_,rfl⟩
  have tip : NavigationCommit.ParentTip t.heap r d a [] emptyImage := by
    refine ⟨⟨_,published,rfl⟩,⟨desc,term,desc_,rfl,rfl,?_⟩,rd.symm,da,by simp,?_⟩
    · rw [NavigationPageArena.flat,Arena.clearedRows_lookup,ite_eq_right (by simp [rt.symm,dt.symm,ta]),Arena.project_lookup,term_]
      apply congrArg some;funext j;fin_cases j <;> rfl
    · simp [Incremental.ResidentBase.Image.rows,emptyImage,Incremental.ResidentBase.emptyChart,Incremental.ResidentBase.footprint]
  have all_ := Routine.seq_runs 0 (blankPtr_runs (R:=43) (F:=4) s 45)
    (Routine.seq_runs 0 (blankPtr_runs (R:=43) (F:=4) s₁ 46) (Routine.seq_runs 0 (blankPtr_runs (R:=43) (F:=4) s₂ 43)
      (Routine.seq_runs 0 (prepare.sound 0 init).1 call)))
  have finalKeys : t.heap.keys=insert a (insert term (insert d (insert r s.heap.keys))) := by
    change m.heap.keys=_
    rw [keys,show (b.base (K:=8)).heap.keys=h.keys from rfl,bk]
    exact congrArg (insert a) (k₃.trans (congrArg (insert term) (k₂.trans (congrArg (insert d) k₁))))
  have names (j) (mem : j∈s.heap.keys) : j≠r ∧ j≠d ∧ j≠term ∧ j≠a := by
    have one : j∈s₁.heap.keys := k₁ ▸ Finset.mem_insert_of_mem mem
    have two : j∈s₂.heap.keys := k₂ ▸ Finset.mem_insert_of_mem one
    have three : j∈s₃.heap.keys := k₃ ▸ Finset.mem_insert_of_mem two
    exact ⟨fun eq => freeR (eq ▸ mem),fun eq => freeD (eq ▸ one),fun eq => freeT (eq ▸ two),fun eq => free (eq ▸ (bk ▸ three : j∈h.keys))⟩
  have same (j) (mem : j∈s.heap.keys) : t.heap.lookup j=s.heap.lookup j := by
    obtain ⟨er,ed,et,ea⟩ := names _ mem
    exact (frame j er ea).trans ((none_ j er ed et).trans ((reg₃ j et).trans ((reg₂ j ed).trans (reg₁ j er))))
  have not_ (j) (inside : j∈[a,term,d,r]) : j∉s.heap.keys := by
    intro mem
    obtain ⟨er,ed,et,ea⟩ := names _ mem;simp [ea,et,ed,er] at inside
  have bs : b.size=s.size+3 := by change h.keys.card=s.size+3;rw [bk];change s₃.size=s.size+3;omega
  refine ⟨t,r,d,a,term,all_.mono (by decide) ?_,?_,⟨receipts,rep,address,by simp [NavigationRetirement.Foreign],tip⟩,
    rfl,rfl,addr,rfl,(untouched 17 (by decide) (by decide)).trans head,⟨_,desc_,rfl⟩,⟨_,published,rfl,rfl⟩,finalKeys,same,not_,?_⟩
  · change max (s.size+1) (max (s₁.size+1) (max (s₂.size+1) (max s₃.size (b.size+1))))≤s.size+4;omega
  · change m.size=s.size+4;change m.size=b.size+1 at space;omega
  · apply Finmap.ext_lookup;intro j;rw [Arena.clearedRows_lookup]
    by_cases inside : j∈[a,term,d,r]
    · rw [ite_eq_left inside,Finmap.lookup_eq_none.mpr (fun m => not_ j inside (Finmap.mem_keys.mpr m))]
    · rw [ite_eq_right inside]
      by_cases mem : j∈s.heap.keys
      · exact same _ mem
      · have no : j∉t.heap.keys := by
          rw [finalKeys];simp only [Finset.mem_insert];simp only [List.mem_cons,List.not_mem_nil,or_false] at inside;tauto
        rw [Finmap.lookup_eq_none.mpr (fun m => no (Finmap.mem_keys.mpr m)),Finmap.lookup_eq_none.mpr (fun m => mem (Finmap.mem_keys.mpr m))]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationResidentCreate
