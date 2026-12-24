module

public import DCH.Merger.Machine.ClippedMarkRoute
import Mathlib.Tactic

/-! Publish the fresh packet and both retained guards in their existing
source order. The scan uses an exclusive stop pointer in the source
thread and evaluates the three old owner equations at every occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView SharedHandle
open scoped Classical

def Stream (d : Bool) (h : Storage) (stop : Word) : List Occurrence→Prop
  | [] => True
  | q::qs => q.Stored d h (rowWord qs stop) ∧ Stream d h stop qs

theorem Stream.copy {d h k stop ks} (s : Stream d h stop ks)
    (frame : ∀q∈ks,∀i∈q.reads,∀f,read k i f=read h i f) (keys : k.keys=h.keys) : Stream d k stop ks := by
  induction ks with
  | nil => trivial
  | cons q qs ih => exact ⟨s.1.copy (frame q List.mem_cons_self) keys,ih s.2 (fun z m => frame z (.tail _ m))⟩

def verifyEnd : Code := .branch (.equal 157 158) (set 169 0) (set 169 1)
def activeFlag (s : Mem) := s.reg 169=.scalar (if s.reg 157=s.reg 158 then 0 else 1)
def continue_ : Comparison R := .less 19 169
def paintStep (d : Bool) := Routine.seq 5 (paintOccurrence d) (verifyEnd.code 5)
def paintLoop (d : Bool) := Routine.repeatWhile continue_ 5 (paintStep d)
def paintWindow (d : Bool) := Routine.seq 5 (verifyEnd.code 5) (paintLoop d)
def perMark (d : Bool) := (readOccurrence d).cost+1+paintMark.cost+1+verifyEnd.cost+2

theorem verify_end (s : Mem) :
    verifyEnd.exec s=some (s.put 169 (.scalar (if s.reg 157=s.reg 158 then 0 else 1))) := by
  by_cases ok : s.reg 157=s.reg 158 <;> simp [verifyEnd,Script.exec,Comparison.target,ok,BridgeCode.set,assign,Atom.exec,Assignment.eval]

def writeList {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ) (ks : List Occurrence) (h : Storage) :=
  ks.foldl (fun st q => painted st q.record q.shell.point (name ((opts.mark q.shell.point).owner.map addr))) h

structure Publishing (P : Set ℕ) (h k : Storage) : Prop where
  keys : k.keys=h.keys
  keep : ∀i f,i∉P ∨ f≠0 ∧ f≠1 → read k i f=read h i f

theorem paint_loop_runs (s : Mem) {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ) (d : Bool) (ks : List Occurrence)
    (stop : Word) (st : Stream d s.heap stop ks) (P : Set ℕ)
    (write : ∀q∈ks,q.record∈P) (apart : ∀q∈ks,∀i∈q.reads,i∉P) (privateEq : ∀k∈opts.candidates,addr k∉P)
    (eqs : ∀k∈opts.candidates,Equation s.heap addr k) (ports : ready s opts addr)
    (current : s.reg 157=rowWord ks stop) (tail : s.reg 158=stop)
    (different : ∀q∈ks,Word.ptr q.shell.addr≠stop) (zero : s.reg 19=.scalar 0) (flag : activeFlag s) :
    ∃ t,(paintLoop d).Runs s t (perMark d*ks.length+1) s.size ∧ t.heap=writeList opts addr ks s.heap ∧
      Publishing P s.heap t.heap ∧ ∀j : Reg,j∉scratch → t.reg j=s.reg j := by
  induction ks generalizing s with
  | nil =>
    have end_ : continue_.target s=some false := by
      change s.reg 157=stop at current
      simp only [activeFlag,current,tail,ite_true] at flag
      norm_num [continue_,Comparison.target,zero,flag]
    exact ⟨s,by simpa [paintLoop] using (Routine.while_done (reg:=5) (body:=paintStep d) end_),rfl,⟨rfl,fun _ _ _ => rfl⟩,fun _ _ => rfl⟩
  | cons q qs ih =>
    have at_ : s.reg 157=.ptr q.shell.addr := current
    have live : continue_.target s=some true := by
      have ne := different q List.mem_cons_self
      simp only [activeFlag,at_,tail,ne,ite_false] at flag
      norm_num [continue_,Comparison.target,zero,flag]
    obtain ⟨u,paint,changed,next,_,_,keys,keep,regs⟩ := paint_occurrence s opts addr d q _ st.1 eqs at_ ports
    let w := u.put 169 (.scalar (if u.reg 157=u.reg 158 then 0 else 1))
    have step := Routine.seq_runs 5 paint ((verifyEnd.sound 5 (verify_end u)).1)
    have stable (j : Reg) (safe : j∉scratch) : w.reg j=s.reg j := by
      have ne : j≠169 := fun eq => safe (by simp [scratch,eq])
      simpa [w,Store.put,ne] using regs j safe
    have kept : Publishing P s.heap w.heap := ⟨keys,fun j f h =>
      keep j f (h.imp_left fun no eq => no (eq ▸ write _ List.mem_cons_self))⟩
    have rest := st.2.copy (fun z m i im f => kept.keep i f (.inl (apart z (.tail _ m) i im))) kept.keys
    have models (k : Shortcut) (m : k∈opts.candidates) : Equation w.heap addr k :=
      ⟨(kept.keep (addr k) 0 (.inl (privateEq k m))).trans (eqs k m).slope,
        (kept.keep (addr k) 4 (.inl (privateEq k m))).trans (eqs k m).intercept,
        (kept.keep (addr k) 5 (.inl (privateEq k m))).trans (eqs k m).denom⟩
    have ok : ready w opts addr := ⟨(stable _ (by decide)).trans ports.1,(stable _ (by decide)).trans ports.2.1,
      (stable _ (by decide)).trans ports.2.2.1,(stable _ (by decide)).trans ports.2.2.2⟩
    obtain ⟨t,walk,result,done_,frame⟩ := ih w rest (fun z m => write z (.tail _ m)) (fun z m => apart z (.tail _ m)) models ok next
      ((stable 158 (by decide)).trans tail) (fun z m => different z (.tail _ m)) ((stable 19 (by decide)).trans zero) rfl
    refine ⟨t,(Routine.while_step live step walk).mono ?_ (by simp [Store.size,Store.put,w,keys]),?_,⟨done_.keys.trans kept.keys,
      fun i f h => (done_.keep i f h).trans (kept.keep i f h)⟩,fun j safe => (frame j safe).trans (stable j safe)⟩
    · simp [perMark,Nat.mul_add];omega
    · change t.heap=writeList opts addr qs (painted s.heap q.record q.shell.point (name ((opts.mark q.shell.point).owner.map addr)))
      rw [←changed];exact result

theorem paint_window_runs (s : Mem) {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ) (d : Bool) (ks : List Occurrence)
    (stop : Word) (st : Stream d s.heap stop ks) (P : Set ℕ)
    (write : ∀q∈ks,q.record∈P) (apart : ∀q∈ks,∀i∈q.reads,i∉P) (privateEq : ∀k∈opts.candidates,addr k∉P)
    (eqs : ∀k∈opts.candidates,Equation s.heap addr k) (ports : ready s opts addr)
    (current : s.reg 157=rowWord ks stop) (tail : s.reg 158=stop)
    (different : ∀q∈ks,Word.ptr q.shell.addr≠stop) (zero : s.reg 19=.scalar 0) :
    ∃ t,(paintWindow d).Runs s t (perMark d*ks.length+verifyEnd.cost+2) s.size ∧
      t.heap=writeList opts addr ks s.heap ∧ Publishing P s.heap t.heap ∧ ∀j : Reg,j∉scratch → t.reg j=s.reg j := by
  let u := s.put 169 (.scalar (if s.reg 157=s.reg 158 then 0 else 1))
  have ok : ready u opts addr := ports
  obtain ⟨t,loop_,heap,frame,regs⟩ := paint_loop_runs u opts addr d ks stop st P write apart privateEq eqs ok current tail different zero rfl
  have run := Routine.seq_runs 5 ((verifyEnd.sound 5 (verify_end s)).1) loop_
  refine ⟨t,run.mono (by omega) (by change max s.size s.size≤s.size;simp),heap,frame,?_⟩
  intro i h;have ne : i≠169 := fun eq => h (by simp [scratch,eq])
  simpa [u,Store.put,ne] using regs i h


theorem writeList_keys {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ) (ks : List Occurrence) (h : Storage) :
    (writeList opts addr ks h).keys=h.keys := by
  induction ks generalizing h with
  | nil => rfl
  | cons q qs ih => exact (ih _).trans (by simp only [painted,set_keys])

theorem writeList_away {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ) (ks : List Occurrence) (h : Storage)
    (i : ℕ) (off : i∉ks.map Occurrence.record) (f : Fin 9) : read (writeList opts addr ks h) i f=read h i f := by
  induction ks generalizing h with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    exact (ih _ off.2).trans ((read_set_other _ _ _ _ _ _ (.inl off.1)).trans (read_set_other _ _ _ _ _ _ (.inl off.1)))

theorem writeList_result {v : SpliceView} (opts : AnchorOwners v) (addr : Shortcut→ℕ) (ks : List Occurrence) (h : Storage)
    (nd : (ks.map Occurrence.record).Nodup) (live : ∀q∈ks,q.record∈h.keys) :
    ∀q∈ks,let k := writeList opts addr ks h
      read k q.record 0=some (.scalar q.shell.point.1) ∧ read k q.record 1=some (name ((opts.mark q.shell.point).owner.map addr)) := by
  induction ks generalizing h with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
    let k := painted h q.record q.shell.point (name ((opts.mark q.shell.point).owner.map addr))
    have keys : k.keys=h.keys := by simp only [k,painted,set_keys]
    have one := live q List.mem_cons_self
    intro z m
    change read (writeList opts addr qs k) z.record 0=_ ∧ read (writeList opts addr qs k) z.record 1=_
    rcases List.mem_cons.mp m with rfl|later
    · rw [writeList_away _ _ _ _ _ off 0,writeList_away _ _ _ _ _ off 1]
      have here := show z.record∈(setField h z.record 0 (.scalar z.shell.point.1)).keys by rwa [set_keys]
      simp [k,painted,set_read here,set_read one]
    · exact ih k unique (fun x xm => keys ▸ live x (.tail _ xm)) z later

/-- The native heap after the pass contains exactly the bank of marked
vertices generated by Apply Shortcuts, in source order and with the
updated (retained) owner family. -/
theorem apply_marks (s : Mem) {S T U H} (c : ApplyShortcuts.Cursor) (L : List Point)
    (rep : ApplyShortcuts.Rep S T H c.chain) (edit : (c.view L).Valid T U) (shrink : upperClosure U⊆upperClosure T)
    (d : Bool) (ks : List Occurrence) (shape : ks.map (fun q => q.shell.point)=(c.view L).patch)
    (addr : Shortcut→ℕ) (stop : Word) (st : Stream d s.heap stop ks) (P : Set ℕ)
    (owned : ∀q∈ks,q.record∈P) (apart : ∀q∈ks,∀i∈q.reads,i∉P) (privateEq : ∀k∈(c.owners L).candidates,addr k∉P)
    (eqs : ∀k∈(c.owners L).candidates,Equation s.heap addr k) (ports : ready s (c.owners L) addr)
    (current : s.reg 157=rowWord ks stop) (tail : s.reg 158=stop) (different : ∀q∈ks,Word.ptr q.shell.addr≠stop)
    (zero : s.reg 19=.scalar 0) (unique : (ks.map Occurrence.record).Nodup) :
    let result := ApplyShortcuts.apply c L
    let active := retain H result.discard
    ∃ t,(paintWindow d).Runs s t (perMark d*(L.length+2)+verifyEnd.cost+2) s.size ∧
      t.heap=writeList (c.owners L) addr ks s.heap ∧ Publishing P s.heap t.heap ∧ ApplyShortcuts.Rep S U active result.chain ∧
      List.Forall₂ (fun q (m : MarkedVertex) => q.shell.point=m.p ∧ m.Valid active ∧
        read t.heap q.record 0=some (.scalar m.p.1) ∧ read t.heap q.record 1=some (name (m.owner.map addr))) ks result.window := by
  obtain ⟨t,run,eq,frame,_⟩ := paint_window_runs s (c.owners L) addr d ks stop st P owned apart privateEq eqs ports current tail different zero
  have present {qs : List Occurrence} (chain : Stream d s.heap stop qs) : ∀q∈qs,q.record∈s.heap.keys := by
    induction qs with
    | nil => simp
    | cons z zs ih => intro q m;exact (List.mem_cons.mp m).elim (fun eq => eq ▸ chain.1.record) (ih chain.2 q)
  have writes := writeList_result (c.owners L) addr ks s.heap unique (present st)
  have valid := (ApplyShortcuts.apply_correct c L rep edit shrink).1
  have len : ks.length≤L.length+2 := by
    have h := (c.view L).patch_length
    rw [←shape,List.length_map] at h
    exact h
  refine ⟨t,run.mono (by gcongr) le_rfl,eq,frame,valid,?_⟩
  change List.Forall₂ _ ks ((c.view L).patch.map (c.owners L).mark)
  rw [←shape,List.map_map]
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro q qm
  have mem : (c.owners L).mark q.shell.point∈(ApplyShortcuts.apply c L).window :=
    List.mem_map_of_mem (shape ▸ List.mem_map_of_mem qm)
  exact ⟨rfl,valid.owners _ (List.mem_append_left _ (List.mem_append_right _ mem)),eq ▸ writes q qm⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
