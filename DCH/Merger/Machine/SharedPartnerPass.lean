module

public import DCH.Merger.Machine.SharedPartnerRow
import Mathlib.Tactic

/-! Process the linked contact records in register 26. Each record costs
four bounded endpoint probes and a cursor advance. The sweep allocates no
heap records and preserves the packet, source roots, and saved guards. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.ContactPartners
open PointerMachine FingerTree.Code SourceSplice BridgeCode
open scoped Classical

abbrev Record := ℕ×Row

def flag : Code := .branch (.equal 26 5) (set 37 0) (set 37 1)
def advance : Code := .seq (load 26 8 26) flag
def step : Routine R F := .seq 5 ((probes choices).code 5) (advance.code 5)
def loop : Routine R F := .repeatWhile (.less 19 37) 5 step
def pass : Routine R F := .seq 5 (flag.code 5) loop
def perRow := (probes choices).cost+1+advance.cost+2

abbrev preserved (i : Reg) := reserved i ∧ i≠26 ∧ i≠37

structure Records (h : Storage) (rs : List Record) : Prop where
  data : ∀r∈rs,Stored h r.1 r.2
  links : Links h 8 (rs.map Prod.fst) .nil
  private_ : ∀r∈rs,∀p∈rs,∀b c,c∈p.2.link false b → c.addr≠r.1

theorem Records.next {h r rs} (records : Records h (r::rs)) (v : SpliceView) :
    Records (markAll h (r.2.jobs v)) rs := by
  have apart (a) (m : a∈r::rs) (xy : Cell×Cell) (inc : xy∈r.2.jobs v) : xy.1.addr≠a.1 := by
    obtain ⟨x,hx,k⟩ := List.mem_flatMap.mp (List.mem_filter.mp inc).1
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    rcases List.mem_append.mp hx with l|u
    · exact records.private_ a m r List.mem_cons_self false x (Option.mem_toList.mp l)
    · exact records.private_ a m r List.mem_cons_self true x (Option.mem_toList.mp u)
  refine ⟨fun a m => (records.data a (.tail _ m)).lift _ (apart a (.tail _ m)),?_,
    fun a m p pm => records.private_ a (.tail _ m) p (.tail _ pm)⟩
  exact records.links.2.copy fun i _ => markAll_frame _ _ i 8 (.inl (by decide))

theorem flag_exec (s : Mem) (null : s.reg 5=.nil) :
    flag.exec s=some (s.put 37 (.scalar (if s.reg 26=.nil then 0 else 1))) := by
  by_cases eq : s.reg 26=.nil <;> simp [flag,Script.exec,Comparison.target,BridgeCode.set,assign,Atom.exec,Assignment.eval,null,eq]

theorem loop_runs (s : Mem) (rs : List Record) {v lo hi} (bd : Borders s v lo hi) (records : Records s.heap rs)
    (at_ : s.reg 26=nextAt (rs.map Prod.fst) .nil) (zero : s.reg 19=.scalar 0)
    (run : s.reg 37=.scalar (if s.reg 26=.nil then 0 else 1)) :
    ∃ t,loop.Runs s t (perRow*rs.length+1) s.size ∧ t.heap=markAll s.heap (jobs v (rs.map Prod.snd)) ∧
      ∀i,preserved i → t.reg i=s.reg i := by
  induction rs generalizing s with
  | nil =>
    have no : (Comparison.less 19 37).target s=some false := by simp [Comparison.target,zero,run,at_,nextAt]
    exact ⟨s,by simpa [loop] using Routine.while_done (body:=step) (reg:=5) no,rfl,fun _ _ => rfl⟩
  | cons a rs ih =>
    have arg : s.reg 26=.ptr a.1 := at_
    obtain ⟨u,mark,heap,held⟩ := row_runs s bd (records.data a List.mem_cons_self) arg (records.private_ a List.mem_cons_self a List.mem_cons_self)
    have pointer : u.reg 26=.ptr a.1 := (held 26 (by decide)).trans arg
    have next : read u.heap a.1 8=some (nextAt (rs.map Prod.fst) .nil) := by
      rw [heap,markAll_frame _ _ _ _ (.inl (by decide : (8 : Fin 9)≠5))]
      exact records.links.1
    let k := u.put 26 (nextAt (rs.map Prod.fst) .nil)
    let z := k.put 37 (.scalar (if k.reg 26=.nil then 0 else 1))
    have rd : (load 26 8 26 : Code).exec u=some k := read_exec pointer next
    have nil_ : k.reg 5=.nil := (held 5 (by decide)).trans bd.zero
    have go : advance.exec u=some z := by simp only [advance,Script.exec,rd,Option.bind_some,flag_exec k nil_];rfl
    have advance_ := (advance.sound 5 go).1
    have saved (i : Reg) (hi : preserved i) : z.reg i=s.reg i :=
      (Function.update_of_ne hi.2.2 ..).trans ((Function.update_of_ne hi.2.1 ..).trans (held i hi.1))
    have newBd := bd.lift (a.2.jobs v) heap held
    have bd' : Borders z v lo hi :=
      ⟨(saved 7 (by decide)).trans bd.left,(saved 8 (by decide)).trans bd.right,(saved 5 (by decide)).trans bd.zero,
        bd.lower,bd.upper,newBd.a,newBd.b⟩
    obtain ⟨t,rest,final_,frame⟩ := ih z bd' (heap ▸ records.next v) (by simp [z,k,Store.put]) ((saved 19 (by decide)).trans zero)
      (by simp [z,Store.put])
    have tested : (Comparison.less 19 37).target s=some true := by simp [Comparison.target,run,arg,zero]
    have call := Routine.while_step tested (Routine.seq_runs 5 mark advance_) rest
    have eq : u.size=s.size := by change u.heap.keys.card=_;rw [heap,markAll_keys];rfl
    have eq' : z.size=s.size := eq
    refine ⟨t,call.mono (by simp [perRow,Nat.mul_succ];omega) (by simp [eq,eq']),?_,
      fun i h => (frame i h).trans (saved i h)⟩
    change t.heap=markAll s.heap (a.2.jobs v++jobs v (rs.map Prod.snd))
    rw [markAll_suffix,final_];change markAll u.heap _=_;rw [heap]

theorem pass_runs (s : Mem) (rs : List Record) {v lo hi} (bd : Borders s v lo hi) (records : Records s.heap rs)
    (at_ : s.reg 26=nextAt (rs.map Prod.fst) .nil) (zero : s.reg 19=.scalar 0) :
    ∃ t,pass.Runs s t (perRow*rs.length+flag.cost+2) s.size ∧ t.heap=markAll s.heap (jobs v (rs.map Prod.snd)) ∧
      ∀i,preserved i → t.reg i=s.reg i := by
  let u := s.put 37 (.scalar (if s.reg 26=.nil then 0 else 1))
  have start := (flag.sound 5 (flag_exec s bd.zero)).1
  have b : Borders u v lo hi := ⟨bd.left,bd.right,bd.zero,bd.lower,bd.upper,bd.a,bd.b⟩
  obtain ⟨t,tail,heap,held⟩ := loop_runs u rs b records at_ zero (by simp [u,Store.put])
  exact ⟨t,(Routine.seq_runs 5 start tail).mono (by omega) (by change max s.size s.size≤_;simp),heap,
    fun i good => (held i good).trans (Function.update_of_ne good.2.2 ..)⟩

end DCH.Merger.Physical.SharedHandle.ContactPartners
