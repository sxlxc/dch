module

public import DCH.Merger.Machine.BridgeSave
public import DCH.Merger.Machine.BridgeSeedSeparation

/-! Materialize a proposed old-bridge bypass by reading endpoint shell
pointers. Missing, identical and deleted endpoints are skipped before
their payloads are inspected. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice BypassTable
open Publish (Allocated)
open scoped Classical

structure BankRep (s : Mem) (bank : Bool→List Saved) : Prop where
  dirs : ∀ g f,Directory s.heap (savedArcs (bank g) f)
  heads : ∀ g f,s.reg (headReg g f)=firstArc (savedArcs (bank g) f)

def offer (skipDeleted : Bool) (pivot a : Cell) (b : Option Cell) : Option (Cell×Cell) :=
  b.bind (fun dst => if a.addr=dst.addr ∨ (skipDeleted=true ∧ a.addr=pivot.addr) then none else some (a,dst))

def guardOffer (skipDeleted : Bool) : Code :=
  .branch (.equal 37 5) (assign (.clear 18))
    (.branch (.equal 36 37) (assign (.clear 18))
      (if skipDeleted then .branch (.equal 36 0) (assign (.clear 18)) (assign (.copy 36 18)) else assign (.copy 36 18)))

def checkedSave (g skipDeleted : Bool) : Routine R F :=
  .seq 5 ((guardOffer skipDeleted).code 5) (.branch (.equal 18 5) (.skip R F) (addBypass g))

def checkedCost (g skipDeleted : Bool) := (guardOffer skipDeleted).cost+1+(1+1+(storeBypass g).cost+1)

def added (bank : Bool→List Saved) (g : Bool) (id : ℕ) : Option (Cell×Cell) → Bool→List Saved
  | none => bank
  | some (a,b) => Function.update bank g (⟨id,a,b⟩::bank g)

def privateId (id : ℕ) (o : Option (Cell×Cell)) := (o.map (fun _ => id)).toList

private theorem guard_eval (s : Mem) (g : Bool) (p a : Cell) (b : Option Cell) (src : s.reg 36=.ptr a.addr)
    (dst : s.reg 37=word b) (pivot : s.reg 0=.ptr p.addr) (null : s.reg 5=.nil) :
    (guardOffer g).exec s=some (s.put 18 (word ((offer g p a b).map Prod.fst))) := by
  cases b with
  | none => simp [guardOffer,Script.exec,Comparison.target,dst,null,word,offer,assign,Atom.exec,Assignment.eval]
  | some b =>
    cases g <;> by_cases eq : a.addr=b.addr <;> by_cases gone : a.addr=p.addr <;>
      simp [guardOffer,Script.exec,Comparison.target,src,dst,pivot,null,word,offer,assign,Atom.exec,Assignment.eval,eq,gone]
    grind

theorem checked_save (s : Mem) (g skipDeleted : Bool) (p a : Cell) (b : Option Cell) (bank : Bool→List Saved) (rep : BankRep s bank)
    (src : s.reg 36=.ptr a.addr) (dst : s.reg 37=word b) (pivot : s.reg 0=.ptr p.addr) (nul : s.reg 5=.nil)
    (payload : ∀ u∈offer skipDeleted p a b,HasPayload s.heap u.1 ∧ HasPayload s.heap u.2 ∧ u.1.point.1≠u.2.point.1) :
    let o := offer skipDeleted p a b
    ∃ t,(checkedSave g skipDeleted).Runs s t (checkedCost g skipDeleted) (s.size+1) ∧
      Allocated s.heap t.heap (privateId (fresh s) o) ∧ BankRep t (added bank g (fresh s) o) ∧
      ∀ r : Reg,r∉[18,24,25,26,27,30,31,34] → t.reg r=s.reg r := by
  let o := offer skipDeleted p a b
  let u := s.put 18 (word (o.map Prod.fst))
  have prepare : (guardOffer skipDeleted).exec s=some u := guard_eval s skipDeleted p a b src dst pivot nul
  have first := (Script.sound _ 5 prepare).1
  have held (r : Reg) (ne : r≠18) : u.reg r=s.reg r := Function.update_of_ne ne ..
  have same (i f : Bool) : u.reg (headReg i f)=s.reg (headReg i f) := held _ (by cases i <;> cases f <;> decide)
  change ∃ t, _ ∧ Allocated _ _ (privateId (fresh s) o) ∧ BankRep _ (added bank g (fresh s) o) ∧ _
  cases eq : o with
  | none =>
    have flag : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,u,eq,word,Store.put,nul]
    have branch := Routine.branch_runs (P:=Routine.skip R F) (Q:=addBypass g) flag (Routine.skip_runs u)
    refine ⟨u,(Routine.seq_runs 5 first branch).mono (by simp [checkedCost]) (by change max s.size (max s.size s.size)≤_;omega),
      Allocated.nil,⟨rep.dirs,fun i f => (same i f).trans (rep.heads i f)⟩,?_⟩
    intro r m;exact held r (fun e => m (by simp [e]))
  | some e =>
    obtain ⟨b',hb,rfl⟩ : ∃ b',b=some b' ∧ e=(a,b') := by
      cases b with
      | none => simp [o,offer] at eq
      | some b' =>
        have test := eq
        dsimp only [o,offer,Option.bind_some] at test
        split at test
        next => contradiction
        next => exact ⟨b',rfl,(Option.some.inj test).symm⟩
    obtain ⟨av,bv,ne⟩ := payload _ eq
    have flag : (Comparison.equal 18 5).target u=some false := by simp [Comparison.target,u,eq,word,Store.put,nul]
    obtain ⟨t,save,al,out,back,regs⟩ := addBypass_frame (s:=u) g (held 36 (by decide) |>.trans src)
      ((held 37 (by decide)).trans (show s.reg 37=.ptr b'.addr by rw [dst,hb];rfl))
      av bv ne (bank g) (rep.dirs g) (fun f => (same g f).trans (rep.heads g f))
    have branch := Routine.branch_runs (P:=Routine.skip R F) (Q:=addBypass g) flag save
    refine ⟨t,(Routine.seq_runs 5 first branch).mono (by simp [checkedCost]) (by change max s.size (max s.size (s.size+1))≤_;omega),al,?_,?_⟩
    · constructor
      · intro i f
        by_cases yes : i=g
        · subst i;simpa only [added,Function.update_self,fresh,u,Store.put] using (out f).1
        · simpa only [added,Function.update_of_ne yes] using directory_lift al (rep.dirs i f)
      · intro i f
        by_cases yes : i=g
        · subst i;simpa only [added,Function.update_self,fresh,u,Store.put] using (out f).2
        · have diff : i=(!g) := by cases i <;> cases g <;> simp_all
          rw [added,Function.update_of_ne yes,diff];exact (back f).trans ((same _ f).trans (rep.heads _ f))
    · intro r m
      have split := not_or.mp (fun bad => m (List.mem_cons.mpr bad))
      exact (regs r split.2).trans (held r split.1)

end DCH.Merger.Physical.BridgeCode
