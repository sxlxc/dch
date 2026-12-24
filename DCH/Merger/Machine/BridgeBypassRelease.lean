module

public import DCH.Merger.Machine.BridgeRemove

/-! Release the temporary bypass rows by following field two of the
four saved directories. The profile from Remove makes this a bounded
traversal and accounts for every allocation, including an empty bank. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def releaseAt (r : Reg) : Routine R F := ⟨2,0,fun i => if i=0 then .release r 1 else .halt⟩

theorem release_at (s : Mem) (r : Reg) {a : ℕ} (ptr : s.reg r=.ptr a) (live : a∈s.heap.keys) :
    (releaseAt r).Runs s {s with heap:=s.heap.erase a} 1 s.size := by
  let P := releaseAt r
  have step_ : P.machine.step (P.state P.first s)=some (P.state (1 : Fin 2) {s with heap:=s.heap.erase a}) := by
    simp [P,releaseAt,Routine.machine,Routine.state,PointerMachine.step,ptr,Finmap.mem_keys.mp live]
  refine ⟨(1 : Fin 2),rfl,(Trace.step step_ (.refl _)).weaken le_rfl ?_⟩
  change max s.size (s.heap.erase a).keys.card≤s.size
  rw [Finmap.keys_erase];exact max_le le_rfl Finset.card_erase_le

def eraseAll (h : Storage) (ids : List ℕ) := ids.foldl (fun k i => k.erase i) h

theorem eraseAll_lookup (h : Storage) (ids : List ℕ) (a : ℕ) :
    (eraseAll h ids).lookup a=if a∈ids then none else h.lookup a := by
  induction ids generalizing h with
  | nil => simp [eraseAll]
  | cons i ids ih =>
    rw [show eraseAll h (i::ids)=eraseAll (h.erase i) ids from rfl,ih]
    by_cases eq : a=i
    · subst i;simp [Finmap.lookup_erase]
    · by_cases mem : a∈ids <;> simp [eq,mem,Finmap.lookup_erase_ne eq]

theorem eraseAll_keys (h : Storage) (ids : List ℕ) : (eraseAll h ids).keys=h.keys \ ids.toFinset := by
  induction ids generalizing h with
  | nil => simp [eraseAll]
  | cons i ids ih =>
    rw [show eraseAll h (i::ids)=eraseAll (h.erase i) ids from rfl,ih,Finmap.keys_erase,List.toFinset_cons]
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,not_or]
    tauto

/-- Consume a bounded list, saving the next pointer before each release.
Bypasses use field 2, retired equality rows use field 4. -/
def cutChain (f : Fin 9) (r : Reg) : ℕ→Routine R F
  | 0 => .skip R F
  | n+1 => .branch (.equal r 5) (.skip R F) (.seq 5 ((load r f 32).code 5) <|
      .seq 5 (releaseAt r) <| .seq 5 ((assign (.copy 32 r) : Code).code 5) (cutChain f r n))

abbrev cutList := cutChain 2

theorem cut_chain (f : Fin 9) (r : Reg) (r5 : r≠5) (r32 : r≠32) (n : ℕ) (s : Mem) (ids : List ℕ)
    (fit : ids.length≤n) (once : ids.Nodup) (links : Links s.heap f ids .nil) (start : s.reg r=nextAt ids .nil) (nil_ : s.reg 5=.nil) :
    ∃ t,(cutChain f r n).Runs s t (7*n+1) s.size ∧ t.heap=eraseAll s.heap ids ∧ t.reg r=.nil ∧
      ∀ j,j≠r → j≠32 → t.reg j=s.reg j := by
  induction n generalizing s ids with
  | zero =>
    obtain rfl : ids=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨s,(Routine.skip_runs s).mono (by decide) le_rfl,rfl,start,fun _ _ _ => rfl⟩
  | succ n ih =>
    cases ids with
    | nil =>
      have done_ : (Comparison.equal r 5).target s=some true := by simp [Comparison.target,start,nextAt,nil_]
      exact ⟨s,(Routine.branch_runs (P:=Routine.skip R F) (Q:=_) done_ (Routine.skip_runs s)).mono (by omega) (by simp),rfl,start,fun _ _ _ => rfl⟩
    | cons a rest =>
      have ptr : s.reg r=.ptr a := start
      have go : (Comparison.equal r 5).target s=some false := by simp [Comparison.target,ptr,nil_]
      let u := s.put 32 (nextAt rest .nil)
      let w : Mem := {u with heap:=s.heap.erase a}
      let v := w.put r (nextAt rest .nil)
      have rd : (load r f 32 : Code).exec s=some u := read_exec ptr links.1
      have free := release_at u r ((Function.update_of_ne r32 ..).trans ptr) (Finmap.mem_of_lookup_eq_some (fetch links.1).choose_spec.1)
      have mv : (assign (.copy 32 r) : Code).exec w=some v := rfl
      have keep (k : Reg) (h : k≠r) (other : k≠32) : v.reg k=s.reg k := (Function.update_of_ne h ..).trans (Function.update_of_ne other ..)
      have small : v.size≤s.size := by change (s.heap.erase a).keys.card≤s.heap.keys.card;rw [Finmap.keys_erase];exact Finset.card_erase_le
      have frame := links.2.copy (fun j m => (show read (s.heap.erase a) j f=read s.heap j f by
        have apart : j≠a := fun eq => (List.nodup_cons.mp once).1 (eq ▸ m)
        simp [FingerTree.Code.read,Finmap.lookup_erase_ne apart]))
      obtain ⟨t,run,heap,last,regs⟩ := ih v rest (by simpa using fit) (List.nodup_cons.mp once).2 frame (by simp [v,Store.put]) ((keep 5 r5.symm (by decide)).trans nil_)
      have work := Routine.seq_runs 5 (Script.sound _ 5 rd).1 (Routine.seq_runs 5 free (Routine.seq_runs 5 (Script.sound _ 5 mv).1 run))
      have full := Routine.branch_runs (P:=Routine.skip R F) (Q:=_) go work
      exact ⟨t,full.mono (by change 1+1+(1+1+(1+1+(7*n+1)))+1≤_;omega)
        (by change max s.size (max s.size (max s.size (max v.size v.size)))≤s.size;simp [small]),heap,last,fun j a b => (regs j a b).trans (keep j a b)⟩

def ports4 : List (Bool×Bool) := [(false,false),(false,true),(true,false),(true,true)]
def entries (bank : Bool→List Saved) (i : Bool×Bool) := groupIds (bank i.1) i.2
def registers (i : Bool×Bool) := headReg i.1 i.2
def releaseGroups : List (Bool×Bool)→Routine R F
  | [] => .skip R F
  | i::is => .seq 5 (cutList (registers i) 4) (releaseGroups is)

private theorem groups_run (is : List (Bool×Bool)) (s : Mem) (bank : Bool→List Saved)
    (flags : is.Nodup) (once : (is.flatMap (entries bank)).Nodup) (fit : ∀ i∈is,(entries bank i).length≤4)
    (heads : ∀ i∈is,s.reg (registers i)=nextAt (entries bank i) .nil)
    (lists : ∀ i∈is,Links s.heap 2 (entries bank i) .nil) (nil_ : s.reg 5=.nil) :
    ∃ t,(releaseGroups is).Runs s t (30*is.length+1) s.size ∧ t.heap=eraseAll s.heap (is.flatMap (entries bank)) ∧
      (∀ i∈is,t.reg (registers i)=.nil) ∧ ∀ j,j∉is.map registers → j≠32 → t.reg j=s.reg j := by
  induction is generalizing s with
  | nil => exact ⟨s,(Routine.skip_runs s).mono (by decide) le_rfl,rfl,by simp,fun _ _ _ => rfl⟩
  | cons i is ih =>
    have r5 (i : Bool×Bool) : registers i≠5 := by obtain ⟨a,b⟩ := i;cases a <;> cases b <;> decide
    have r32 (i : Bool×Bool) : registers i≠32 := by obtain ⟨a,b⟩ := i;cases a <;> cases b <;> decide
    have inj : Function.Injective registers := by decide
    have nd := List.nodup_append.mp (show (entries bank i++is.flatMap (entries bank)).Nodup from once)
    obtain ⟨u,cut,h,clear,frame⟩ := cut_chain 2 (registers i) (r5 i) (r32 i) 4 s _ (fit i List.mem_cons_self) nd.1 (lists i List.mem_cons_self)
      (heads i List.mem_cons_self) nil_
    have small : u.size≤s.size := by rw [Store.size,h,eraseAll_keys];exact Finset.card_le_card Finset.sdiff_subset
    have port (j : Bool×Bool) (m : j∈is) : u.reg (registers j)=s.reg (registers j) :=
      frame _ (fun eq => (List.nodup_cons.mp flags).1 (inj eq ▸ m)) (r32 j)
    have list_ (j) (m : j∈is) : Links u.heap 2 (entries bank j) .nil :=
      (lists j (.tail _ m)).copy (fun a ha => by
        have no : a∉entries bank i := fun hit => nd.2.2 a hit a (List.mem_flatMap.mpr ⟨j,m,ha⟩) rfl
        simp [FingerTree.Code.read,h,eraseAll_lookup,no])
    obtain ⟨t,rest,heap,cleared,kept⟩ := ih u (List.nodup_cons.mp flags).2 nd.2.1 (fun j m => fit j (.tail _ m))
      (fun j m => (port j m).trans (heads j (.tail _ m))) list_ ((frame 5 (r5 i).symm (by decide)).trans nil_)
    refine ⟨t,(Routine.seq_runs 5 cut rest).mono (by simp only [List.length_cons];omega) (by simp [small]),?_,?_,?_⟩
    · rw [heap,h];simp [eraseAll]
    · intro j m;rcases List.mem_cons.mp m with rfl|m
      · exact (kept _ (fun mem => (List.nodup_cons.mp flags).1 ((List.mem_map_of_injective inj).mp mem)) (r32 j)).trans clear
      · exact cleared j m
    · intro j no n32;simp only [List.map_cons,List.mem_cons,not_or] at no;exact (kept _ no.2 n32).trans (frame _ no.1 n32)

theorem all_rows (bank : Bool→List Saved) : ports4.flatMap (entries bank)=bankIds bank := by
  simp [ports4,entries,bankIds,sideIds,List.append_assoc]

structure ReleaseReady (s : Mem) (bank : Bool→List Saved) : Prop where
  links : ∀g f,Links s.heap 2 (groupIds (bank g) f) .nil
  heads : ∀g f,s.reg (headReg g f)=firstArc (savedArcs (bank g) f)

theorem releaseReady {s : Mem} {bank} (rep : BankRep s bank) : ReleaseReady s bank := by
  have arcs {as : List Arc} (r : Directory s.heap as) : Links s.heap 2 (as.map Arc.row) .nil := by
    induction r with
    | nil => trivial
    | cons a as _ _ link _ _ ih => exact ⟨by simpa [firstArc,nextAt,Function.comp_def] using link,ih⟩
  exact ⟨fun g f => arcs (rep.dirs g f),rep.heads⟩

theorem release_lists (s : Mem) (bank : Bool→List Saved) (ids : List ℕ) (all_ : (bankIds bank).Perm ids)
    (small : ids.length≤4) (once : ids.Nodup) (rep : ReleaseReady s bank) (nil_ : s.reg 5=.nil) :
    ∃ t,(releaseGroups ports4).Runs s t 121 s.size ∧ t.heap=eraseAll s.heap ids ∧ t.heap.keys=s.heap.keys \ ids.toFinset ∧
      (∀ g f,t.reg (headReg g f)=.nil) ∧ ∀ k,k∉[24,25,26,27,32] → t.reg k=s.reg k := by
  have perm := all_rows bank ▸ all_
  change (ports4.flatMap (entries bank)).Perm ids at perm
  have count (i) (m : i∈ports4) : (entries bank i).length≤4 := by
    obtain ⟨bef,aft,cut⟩ := List.append_of_mem m
    have len := perm.length_eq
    rw [cut,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append] at len
    omega
  obtain ⟨t,run,heap,cleared,keep⟩ := groups_run ports4 s bank (by decide) (perm.nodup_iff.mpr once) count
    (fun i _ => by simpa [registers,entries,groupIds,firstArc,nextAt,Function.comp_def] using rep.heads i.1 i.2)
    (fun i _ => rep.links i.1 i.2) nil_
  have same : t.heap=eraseAll s.heap ids := by
    rw [heap];apply Finmap.ext_lookup;intro i;simp only [eraseAll_lookup,perm.mem_iff]
  refine ⟨t,run,same,same ▸ eraseAll_keys ..,fun g f => cleared (g,f) (by cases g <;> cases f <;> decide),?_⟩
  intro k n;simp only [List.mem_cons,not_or] at n
  exact keep k (by simp [ports4,registers,headReg,n]) n.2.2.2.2.1

theorem release_bypasses (s : Mem) (bank : Bool→List Saved) (ids : List ℕ) (all_ : (bankIds bank).Perm ids)
    (small : ids.length≤4) (once : ids.Nodup) (rep : BankRep s bank) (nil_ : s.reg 5=.nil) :
    ∃ t,(releaseGroups ports4).Runs s t 121 s.size ∧ t.heap=eraseAll s.heap ids ∧ t.heap.keys=s.heap.keys \ ids.toFinset ∧
      (∀ g f,t.reg (headReg g f)=.nil) ∧ ∀ k,k∉[24,25,26,27,32] → t.reg k=s.reg k :=
  release_lists s bank ids all_ small once (releaseReady rep) nil_

end DCH.Merger.Physical.BridgeCode.Capture
