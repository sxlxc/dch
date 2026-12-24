module

public import DCH.Merger.Machine.BridgeCaptureSource

/-! Build the four directional FindBridge directories before changing the
old source threads. Two incident slots each contribute at most one bypass
per owner, and untouched heap rows survive the complete capture. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice
open Publish (Allocated)
open scoped Classical

abbrev Stage := Bool×Bool

def stages : List Stage := [(true,true),(true,false),(false,true),(false,false)]

def owner (d : Bool) (i : Stage) := if i.2 then d else !d

def proposal (p : Cell) (near : Bool→Option Cell) (rs : Bool→Option Record) (i : Stage) :=
  proposed i.2 p (near i.1) (rs i.1)

structure Readable (s : Mem) (p : Cell) (near : Bool→Option Cell) (rs : Bool→Option Record) : Prop where
  pivot : s.reg 0=.ptr p.addr
  nul : s.reg 5=.nil
  address : ∀ left,s.reg (reg left)=slot (rs left)
  entries : ∀ left,∀ u∈rs left,u.Stored s.heap
  link : ∀ left,read s.heap p.addr (neighbor left)=some (word (near left))
  valid : ∀ i,∀ pair∈proposal p near rs i,HasPayload s.heap pair.1 ∧ HasPayload s.heap pair.2 ∧ pair.1.point.1≠pair.2.point.1

theorem Readable.lift {s t : Mem} {p near rs ids} (before : Readable s p near rs) (al : Allocated s.heap t.heap ids)
    (regs : ∀ k,kept k → t.reg k=s.reg k) : Readable t p near rs := by
  refine ⟨(regs 0 (by unfold kept;decide)).trans before.pivot,(regs 5 (by unfold kept;decide)).trans before.nul,
    fun side => (regs _ (by unfold kept;cases side <;> decide)).trans (before.address side),?_,
    fun side => allocated_read al (before.link side),?_⟩
  · intro side r m
    have stored := before.entries side r m
    exact ⟨allocated_read al stored.edit,allocated_read al stored.keep,allocated_read al stored.target⟩
  · intro i pair m
    obtain ⟨a,b,ne⟩ := before.valid i pair m
    exact ⟨payload_lift al a,payload_lift al b,ne⟩

def pass (d : Bool) : List Stage→Routine R F
  | [] => .skip R F
  | i::rest => .seq 5 (source d i.1 i.2) (pass d rest)

def passCost (d : Bool) : List Stage→ℕ
  | [] => 1
  | i::rest => cost d i.1 i.2+1+passCost d rest

def pairs (d : Bool) (p : Cell) (near : Bool→Option Cell) (rs : Bool→Option Record) (g : Bool) : List Stage→List (Cell×Cell)
  | [] => []
  | i::tail => pairs d p near rs g tail ++ (if g=owner d i then (proposal p near rs i).toList else [])

def savedCells (e : Saved) := (e.origin,e.dest)

private theorem combine {a b c : Storage} {before after} (h : Allocated a b before) (t : Allocated b c after) :
    Allocated a c (after++before) := by
  induction t with
  | nil => exact h
  | push _ i row fresh ih => exact .push ih i row fresh

private theorem shape (bank : Bool→List Saved) (g side : Bool) (id : ℕ) (o : Option (Cell×Cell)) :
    ((added bank side id o g).map savedCells)=(if g=side then o.toList else [])++(bank g).map savedCells := by
  cases o with
  | none => by_cases eq : g=side <;> simp [added,eq]
  | some pair => obtain ⟨a,b⟩ := pair;by_cases eq : g=side <;> simp [added,eq,savedCells,Function.update_of_ne]

private theorem allocated_or_kept (bank : Bool→List Saved) (g side : Bool) (id : ℕ) (o : Option (Cell×Cell))
    (e : Saved) (mem : e∈added bank side id o g) : e.row∈privateId id o ∨ e∈bank g := by
  cases o with
  | none => exact .inr mem
  | some q =>
    obtain ⟨l,r⟩ := q
    by_cases same : g=side
    · subst g;simp only [added,Function.update_self,List.mem_cons] at mem
      rcases mem with rfl|m
      · exact .inl (by simp [privateId])
      · exact .inr m
    · exact .inr (by simpa [added,Function.update_of_ne same] using mem)

def groupIds (rows : List Saved) (f : Bool) := (savedArcs rows f).map Arc.row
def sideIds (rows : List Saved) := groupIds rows false++groupIds rows true
def bankIds (bank : Bool→List Saved) := sideIds (bank false)++sideIds (bank true)

private theorem grow_side (r : Saved) (rs : List Saved) (diff : r.origin.point.1≠r.dest.point.1) :
    (sideIds (r::rs)).Perm (r.row::sideIds rs) := by
  rcases lt_or_gt_of_ne diff with h|h
  · simp [sideIds,groupIds,savedArcs,Saved.directed,h,h.not_gt,Saved.arc]
  · simp [sideIds,groupIds,savedArcs,Saved.directed,h,h.not_gt,Saved.arc]

private theorem grow_ids (bank : Bool→List Saved) (side : Bool) (id : ℕ) (o : Option (Cell×Cell))
    (good : ∀ q∈o,q.1.point.1≠q.2.point.1) :
    (bankIds (added bank side id o)).Perm (privateId id o++bankIds bank) := by
  cases o with
  | none => simp [added,privateId]
  | some q =>
    obtain ⟨a,b⟩ := q
    have h := good _ rfl
    cases side
    · simpa [bankIds,added,privateId] using (grow_side ⟨id,a,b⟩ (bank false) h).append_right (sideIds (bank true))
    · simpa [bankIds,added,privateId] using (List.Perm.append_left (sideIds (bank false)) (grow_side ⟨id,a,b⟩ (bank true) h)).trans List.perm_middle

theorem pass_run_all (d : Bool) (p : Cell) (near : Bool→Option Cell) (rs : Bool→Option Record) (is : List Stage)
    (s : Mem) (input : Readable s p near rs) (bank : Bool→List Saved) (rep : BankRep s bank) :
    ∃ t ids out,(pass d is).Runs s t (passCost d is) (s.size+is.length) ∧ Allocated s.heap t.heap ids ∧
      ids.length ≤ is.length ∧ BankRep t out ∧
      (∀ g,(out g).map savedCells=pairs d p near rs g is++(bank g).map savedCells) ∧
      (∀g,∀e∈out g,e.row∈ids ∨ e∈bank g) ∧ (bankIds out).Perm (ids++bankIds bank) ∧ ∀ k,kept k → t.reg k=s.reg k := by
  induction is generalizing s bank with
  | nil => exact ⟨s,[],bank,(Routine.skip_runs s).mono (Nat.zero_le _) (by simp),.nil,le_rfl,rep,fun _ => rfl,fun _ _ m => .inr m,List.Perm.refl _,fun _ _ => rfl⟩
  | cons i is ih =>
    let o := proposal p near rs i
    let head := privateId (fresh s) o
    let mid := added bank (owner d i) (fresh s) o
    obtain ⟨u,one,al,rep',regs⟩ := source_run s d i.1 i.2 p (near i.1) (rs i.1) bank rep input.pivot input.nul
      (input.address _) (input.entries _) (input.link _) (input.valid i)
    have ac : Allocated s.heap u.heap head := al
    have len : head.length≤1 := by change (privateId _ o).length≤1;cases o <;> simp [privateId]
    have size : u.size=s.size+head.length := ac.size
    obtain ⟨t,ids,out,rest,more,cap,dirs,correct,allocated_,perm,held⟩ := ih u (input.lift ac regs) mid rep'
    refine ⟨t,ids++head,out,(Routine.seq_runs 5 one rest).mono le_rfl (by simp only [List.length_cons];omega),
      combine ac more,by simp only [List.length_append,List.length_cons];omega,dirs,?_,?_,?_,fun k hk => (held k hk).trans (regs k hk)⟩
    · intro g;rw [correct,show mid=added bank (owner d i) (fresh s) o from rfl,shape]
      simp only [pairs,List.append_assoc,o]
    · intro g e mem
      rcases allocated_ g e mem with fresh|kept_
      · exact .inl (List.mem_append_left _ fresh)
      · exact (allocated_or_kept bank g (owner d i) (fresh s) o e kept_).imp_left (List.mem_append_right ids)

    · have growth := grow_ids bank (owner d i) (fresh s) o (fun q m => (input.valid i q m).2.2)
      exact (perm.trans (List.Perm.append_left ids growth)).trans (List.append_assoc .. ▸ List.Perm.refl _)

theorem pass_run (d : Bool) (p : Cell) (near : Bool→Option Cell) (rs : Bool→Option Record) (is : List Stage)
    (s : Mem) (input : Readable s p near rs) (bank : Bool→List Saved) (rep : BankRep s bank) :
    ∃ t ids out,(pass d is).Runs s t (passCost d is) (s.size+is.length) ∧ Allocated s.heap t.heap ids ∧
      ids.length ≤ is.length ∧ BankRep t out ∧
      (∀ g,(out g).map savedCells=pairs d p near rs g is++(bank g).map savedCells) ∧
      (∀g,∀e∈out g,e.row∈ids ∨ e∈bank g) ∧ ∀ k,kept k → t.reg k=s.reg k := by
  obtain ⟨t,ids,out,run,al,small,dirs,model,homes,_,regs⟩ := pass_run_all d p near rs is s input bank rep
  exact ⟨t,ids,out,run,al,small,dirs,model,homes,regs⟩

def clearBanks : Code := ops [.assignment (.clear 24),.assignment (.clear 25),.assignment (.clear 26),.assignment (.clear 27)]

def capture (d : Bool) : Routine R F := .seq 5 (clearBanks.code 5) (pass d stages)

theorem capture_run_all (s : Mem) (d : Bool) (p : Cell) (near : Bool→Option Cell) (rs : Bool→Option Record) (input : Readable s p near rs) :
    ∃ t ids bank,(capture d).Runs s t (clearBanks.cost+1+passCost d stages) (s.size+4) ∧
      Allocated s.heap t.heap ids ∧ ids.length≤4 ∧ BankRep t bank ∧
      (∀ g,(bank g).map savedCells=pairs d p near rs g stages) ∧ (∀g,∀e∈bank g,e.row∈ids) ∧ (bankIds bank).Perm ids ∧ ∀ k,kept k → t.reg k=s.reg k := by
  let u := (((s.put 24 .nil).put 25 .nil).put 26 .nil).put 27 .nil
  have reset : clearBanks.exec s=some u := rfl
  have frame (k : Reg) (safe : kept k) : u.reg k=s.reg k := by
    simp only [kept,List.mem_cons,not_or] at safe
    simp [u,Store.put,safe]
  have empty : BankRep u (fun _ => []) := ⟨fun _ _ => .nil,fun g f => by cases g <;> cases f <;> rfl⟩
  obtain ⟨t,ids,out,run,al,len,dirs,ports,homes,all_,regs⟩ := pass_run_all d p near rs stages u (input.lift Allocated.nil frame) _ empty
  exact ⟨t,ids,out,(Routine.seq_runs 5 (Script.sound _ 5 reset).1 run).mono le_rfl (by change max s.size (s.size+4)≤s.size+4;omega),
    al,len,dirs,fun g => by simpa using ports g,fun g e m => (homes g e m).resolve_right (by simp),by simpa [bankIds,sideIds,groupIds,savedArcs] using all_,fun k hk => (regs k hk).trans (frame k hk)⟩

theorem capture_run (s : Mem) (d : Bool) (p : Cell) (near : Bool→Option Cell) (rs : Bool→Option Record) (input : Readable s p near rs) :
    ∃ t ids bank,(capture d).Runs s t (clearBanks.cost+1+passCost d stages) (s.size+4) ∧
      Allocated s.heap t.heap ids ∧ ids.length≤4 ∧ BankRep t bank ∧
      (∀ g,(bank g).map savedCells=pairs d p near rs g stages) ∧ (∀g,∀e∈bank g,e.row∈ids) ∧ ∀ k,kept k → t.reg k=s.reg k := by
  obtain ⟨t,ids,vals,run,al,cap,dirs,model,homes,_,regs⟩ := capture_run_all s d p near rs input
  exact ⟨t,ids,vals,run,al,cap,dirs,model,homes,regs⟩

end DCH.Merger.Physical.BridgeCode.Capture
