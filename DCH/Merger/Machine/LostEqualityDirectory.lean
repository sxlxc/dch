module

public import DCH.Merger.Machine.LostEqualityRefresh

/-! Each site cell names its right endpoint in field 3. Once the crossing
proposal traversal is over, a linear walk installs a pointer to the
incoming site cell in field 8 of that endpoint. The same walk can start
and stop inside the site chain when replacing a sublist. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode
open scoped Classical

abbrev Stamps := List (ℕ×ℕ)
def stampHead (stop : Word) : Stamps→Word | []=>stop | (i,_)::_=>.ptr i

def StampRows (h : Storage) (stop : Word) : Stamps→Prop
  | []=>True
  | (i,owner)::tail=>read h i 3=some (.ptr owner) ∧ read h i 1=some (stampHead stop tail) ∧
      owner∈h.keys ∧ Word.ptr i≠stop ∧ StampRows h stop tail

def Stamped (h k : Storage) (xs : Stamps) := k.keys=h.keys ∧
  (∀i e,(i,e)∈xs → read k e 8=some (.ptr i)) ∧
  ∀a f,a∉xs.map Prod.snd ∨ f≠8 → read k a f=read h a f

theorem StampRows.frame {h k stop xs} (old : StampRows h stop xs) (keys : k.keys=h.keys)
    (frame : ∀a f,f≠8 → read k a f=read h a f) : StampRows k stop xs := by
  induction xs with
  | nil => trivial
  | cons u us ih => exact ⟨(frame _ _ (by decide)).trans old.1,(frame _ _ (by decide)).trans old.2.1,keys ▸ old.2.2.1,old.2.2.2.1,ih old.2.2.2.2⟩

def stampCheck : Code := .branch (.equal 64 65) (set 67 0) (set 67 1)
def stampNext : Code := .seq (load 64 3 66) <| .seq (putField 66 8 64) <| .seq (load 64 1 64) stampCheck
def stampLoop : Routine R F := .repeatWhile (.less 54 67) 5 (stampNext.code 5)
def publishSites : Routine R F := .seq 5 (stampCheck.code 5) stampLoop

private theorem test_stamp (s : Mem) : stampCheck.exec s=some (s.put 67 (.scalar (if s.reg 64=s.reg 65 then 0 else 1))) := by
  by_cases eq : s.reg 64=s.reg 65 <;> simp [stampCheck,Script.exec,Comparison.target,eq,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem stamp_loop (s : Mem) (stop : Word) (xs : Stamps) (st : StampRows s.heap stop xs) (unique : (xs.map Prod.snd).Nodup)
    (at_ : s.reg 64=stampHead stop xs) (done_ : s.reg 65=stop) (zero : s.reg 54=.scalar 0)
    (flag : s.reg 67=.scalar (if s.reg 64=s.reg 65 then 0 else 1)) :
    ∃t,stampLoop.Runs s t ((stampNext.cost+2)*xs.length+1) s.size ∧ Stamped s.heap t.heap xs ∧
      ∀i : Reg,i∉[64,66,67] → t.reg i=s.reg i := by
  induction xs generalizing s with
  | nil =>
    have no : (Comparison.less 54 67).target s=some false := by simp [Comparison.target,zero,flag,at_,done_,stampHead]
    exact ⟨s,Routine.while_done no,⟨rfl,by simp,fun _ _ _ => rfl⟩,fun _ _ => rfl⟩
  | cons u us ih =>
    obtain ⟨i,e⟩ := u
    have atI : s.reg 64=.ptr i := at_
    have more : (Comparison.less 54 67).target s=some true := by norm_num [Comparison.target,flag,zero,atI,done_,st.2.2.2.1]
    let a := s.put 66 (.ptr e)
    let b : Mem := {a with heap:=setField a.heap e 8 (.ptr i)}
    let c := b.put 64 (stampHead stop us)
    let v := c.put 67 (.scalar (if c.reg 64=c.reg 65 then 0 else 1))
    have owner : (load 64 3 66 : Code).exec s=some a := read_exec atI st.1
    have save : (putField 66 8 64 : Code).exec a=some b := by
      have wr := putField_exec (s:=a) (b:=66) (v:=64) (f:=8) (show a.reg 66=.ptr e from rfl) st.2.2.1
      simpa only [show a.reg 64=.ptr i from atI,b] using wr
    have frame (a f) (off : a≠e ∨ f≠8) : read v.heap a f=read s.heap a f := read_set_other _ _ _ _ _ _ off
    have advance : (load 64 1 64 : Code).exec b=some c := read_exec (s:=b) atI ((frame i 1 (.inr (by decide))).trans st.2.1)
    have exec : stampNext.exec s=some v := by simp only [stampNext,Script.exec,owner,Option.bind_some,save,advance,test_stamp];rfl
    have kv : v.heap.keys=s.heap.keys := set_keys ..
    have key : v.size=s.size := congrArg Finset.card kv
    have keep (j : Reg) (ne : j∉[64,66,67]) : v.reg j=s.reg j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
      simp [v,c,b,a,Store.put,ne]
    have un := List.nodup_cons.mp unique
    obtain ⟨t,rest,after,hold⟩ := ih v (st.2.2.2.2.frame kv (fun a f off => frame a f (.inr off))) un.2
      rfl ((keep 65 (by decide)).trans done_) ((keep 54 (by decide)).trans zero) rfl
    refine ⟨t,(Routine.while_step more (stampNext.sound 5 exec).1 rest).mono (by simp [Nat.mul_succ];omega)
      (by rw [key];simp),⟨after.1.trans kv,?_,?_⟩,fun j ne => (hold j ne).trans (keep j ne)⟩
    · intro j t' m
      rcases List.mem_cons.mp m with eq|rest
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact (after.2.2 _ 8 (.inl un.1)).trans ((by simp [v,c,b,a,Store.put,set_read st.2.2.1] : read v.heap t' 8=some (.ptr j)))
      · exact after.2.1 j t' rest
    · intro a f hf
      have off : a∉us.map Prod.snd ∨ f≠8 := hf.imp_left (fun no m => no (.tail _ m))
      exact (after.2.2 a f off).trans (frame a f (hf.imp_left (fun no eq => no (eq ▸ List.mem_cons_self))))

theorem publish_sites (s : Mem) (stop : Word) (xs : Stamps) (st : StampRows s.heap stop xs) (unique : (xs.map Prod.snd).Nodup)
    (at_ : s.reg 64=stampHead stop xs) (done_ : s.reg 65=stop) (zero : s.reg 54=.scalar 0) :
    ∃t,publishSites.Runs s t ((stampNext.cost+2)*xs.length+4) s.size ∧ Stamped s.heap t.heap xs ∧
      ∀i : Reg,i∉[64,66,67] → t.reg i=s.reg i := by
  let u := s.put 67 (.scalar (if s.reg 64=s.reg 65 then 0 else 1))
  obtain ⟨t,run,post,keep⟩ := stamp_loop u stop xs st unique at_ done_ zero rfl
  refine ⟨t,(Routine.seq_runs 5 (stampCheck.sound 5 (test_stamp s)).1 run).mono
    (by change 2+1+(_+1)≤_;omega) (by change max s.size s.size≤_;simp),post,?_⟩
  intro i ne
  exact (keep i ne).trans (Function.update_of_ne (fun eq => ne (by simp [eq])) ..)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
