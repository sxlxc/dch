module

public import DCH.Parametric.PublicTickets
import Mathlib.Tactic

/-! Two linked input streams supply caller bases and original line tickets.
A fixed pointer program writes each pair without scanning for coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket.Native.Stamp
open PointerMachine RecordFields Merger Merger.Physical.BridgeCode
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (P : Program)
inductive Stream (P : Program) (h : Merger.Heap P) : Word→Word→List (ℕ×ℕ)→Prop
  | nil : Stream P h .nil .nil []
  | cons {a b k tag r s entries} : h.lookup a=some r → h.lookup b=some s →
    r (P.field 0)=.ptr k → s (P.field 0)=.ptr tag → k∈h.keys →
    Stream P h (r (P.field 1)) (s (P.field 1)) entries →
    Stream P h (.ptr a) (.ptr b) ((k,tag)::entries)

def put (e : Extra 1) (p : ℕ×ℕ) : Extra 1 := Function.update e p.1 (fun _ => .ptr p.2)

private theorem written {h : Merger.Heap P} {a i : ℕ} {r} (lk : h.lookup a=some r) (e : Extra 1) :
    (heap e h).insert a (Function.update (extend r (e a)) (Fin.natAdd P.machine.fields 0) (.ptr i)) =
      heap (put e (a,i)) h := by
  apply Finmap.ext_lookup;intro j
  by_cases same : j=a
  · subst j
    simp only [Finmap.lookup_insert,lookup,lk,Option.map_some,Option.some.injEq]
    funext z
    refine Fin.addCases (fun t => ?_) (fun t => ?_) z
    · have ne : Fin.castAdd 1 t ≠ Fin.natAdd P.machine.fields 0 := by
        intro eq;have := congrArg Fin.val eq;simp at this;omega
      simp [Function.update_of_ne ne]
    · obtain rfl : t=0 := Subsingleton.elim _ _
      simp [put]
  · simp [Finmap.lookup_insert_of_ne _ same,put,Function.update_of_ne same]

def flag : Script 7 (P.machine.fields+1) := .branch (.equal 0 2) (set 3 0) (set 3 1)
def row : Script 7 (P.machine.fields+1) := .seq (ops
  [.read 0 (Fin.castAdd 1 (P.field 0)) 5,.read 1 (Fin.castAdd 1 (P.field 0)) 6,
   .read 0 (Fin.castAdd 1 (P.field 1)) 0,.read 1 (Fin.castAdd 1 (P.field 1)) 1,
   .write 5 (Fin.natAdd P.machine.fields 0) 6]) (flag P)

def loop : Routine 7 (P.machine.fields+1) := .repeatWhile (.less 4 3) 2 ((row P).code 2)

def active (w : Word) : Word := if w=.nil then .scalar 0 else .scalar 1

private theorem flag_exec {s : Store 7 (P.machine.fields+1)} (nil_ : s.reg 2=.nil) :
    (flag P).exec s=some (s.put 3 (active (s.reg 0))) := by
  by_cases h : s.reg 0=.nil <;> simp [flag,Script.exec,Comparison.target,nil_,h,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,active]

theorem run {h : Merger.Heap P} {w v entries} (stream : Stream P h w v entries) (e : Extra 1) (regs : Fin 7→Word)
    (init : regs 0=w) (names : regs 1=v) (zero : regs 4=.scalar 0) (nil_ : regs 2=.nil) (ready : regs 3=active w) :
    let s : Store 7 (P.machine.fields+1) := ⟨regs,heap e h⟩
    ∃t,(loop P).Runs s t (15*entries.length+1) s.size ∧ t.heap=heap (entries.foldl put e) h ∧ t.reg 0=.nil ∧ t.reg 1=.nil := by
  induction stream generalizing e regs with
  | nil =>
    let s : Store 7 (P.machine.fields+1) := ⟨regs,heap e h⟩
    have no : (Comparison.less 4 3).target s=some false := by simp [s,Comparison.target,zero,ready,active]
    exact ⟨s,by simpa [loop] using (Routine.while_done (reg:=2) (body:=(row P).code 2) no),rfl,init,names⟩
  | @cons a b k tag r s entries la lb ptrK ptrTag has tail ih =>
    let start : Store 7 (P.machine.fields+1) := ⟨regs,heap e h⟩
    let rr := Function.update (Function.update (Function.update (Function.update regs (5 : Fin 7) (.ptr k)) 6 (.ptr tag)) 0 (r (P.field 1))) 1 (s (P.field 1))
    let mid : Store 7 (P.machine.fields+1) := ⟨rr,heap (put e (k,tag)) h⟩
    let out := mid.put 3 (active (r (P.field 1)))
    have go : (Comparison.less 4 3).target start=some true := by norm_num [start,Comparison.target,zero,ready,active]
    obtain ⟨br,hbase⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp has))
    have step : (row P).exec start=some out := by
      unfold row
      have raw : (ops [.read 0 (Fin.castAdd 1 (P.field 0)) 5,.read 1 (Fin.castAdd 1 (P.field 0)) 6,
          .read 0 (Fin.castAdd 1 (P.field 1)) 0,.read 1 (Fin.castAdd 1 (P.field 1)) 1,
          .write 5 (Fin.natAdd P.machine.fields 0) 6]).exec start=some mid := by
        simp [start,mid,rr,ops,Script.exec,Atom.exec,Store.put,Function.update,init,names,la,lb,hbase,ptrK,ptrTag,written P hbase]
      simp only [Script.exec,raw,Option.bind_some]
      simpa [out,mid,rr,Store.put,Function.update] using flag_exec P (s:=mid) (by simp [mid,rr,Function.update,nil_])
    obtain ⟨clk,same⟩ := (row P).sound 2 step
    have res := ih (put e (k,tag)) out.reg (by simp [out,mid,rr,Store.put,Function.update])
      (by simp [out,mid,rr,Store.put,Function.update]) (by simp [out,mid,rr,Store.put,Function.update,zero])
      (by simp [out,mid,rr,Store.put,Function.update,nil_]) (by simp [out,Store.put])
    obtain ⟨t,rest,hk,hw,hv⟩ := res
    have combined := Routine.while_step go clk rest
    refine ⟨t,combined.mono ?_ ?_,hk,hw,hv⟩
    · change 13+2+(15*entries.length+1)≤15*(entries.length+1)+1
      omega
    · change max (max start.size start.size) (max out.size out.size)≤start.size
      simp [same]

theorem of_nodes {h : Merger.Heap P} {w v left right} (entries : List (ℕ×ℕ))
    (bases : Nodes P h w left (entries.map Prod.fst)) (tags : Nodes P h v right (entries.map Prod.snd))
    (alive : ∀p∈entries,p.1∈h.keys) : Stream P h w v entries := by
  induction entries generalizing w v left right with
  | nil => cases bases;cases tags;exact .nil
  | cons p rest ih =>
    obtain ⟨a,i⟩ := p
    cases bases with
    | cons hb b0 bt =>
      cases tags with
      | cons hn n0 nt =>
        exact .cons hb hn b0 n0 (alive (a,i) List.mem_cons_self) (ih bt nt (fun p hp => alive p (List.mem_cons_of_mem _ hp)))

def setup : Script 7 (P.machine.fields+1) := .seq (ops [.assignment (.clear 2),.assignment (.constant 0 4)]) (flag P)
def program : Routine 7 (P.machine.fields+1) := .seq 2 ((setup P).code 2) (loop P)

theorem stamp {h : Merger.Heap P} {entries : List (ℕ×ℕ)} (e : Extra 1) (regs : Fin 7→Word)
    {left right} (bases : Nodes P h (regs 0) left (entries.map Prod.fst)) (tags : Nodes P h (regs 1) right (entries.map Prod.snd))
    (alive : ∀p∈entries,p.1∈h.keys) :
    let s : Store 7 (P.machine.fields+1) := ⟨regs,heap e h⟩
    ∃t,(program P).Runs s t (15*entries.length+9) s.size ∧ t.heap=heap (entries.foldl put e) h ∧ t.reg 0=.nil ∧ t.reg 1=.nil := by
  let s : Store 7 (P.machine.fields+1) := ⟨regs,heap e h⟩
  let m := (s.put 2 .nil).put 4 (.scalar 0)
  let t := m.put 3 (active (regs 0))
  have work : (setup P).exec s=some t := by
    have pre : (ops [.assignment (.clear 2),.assignment (.constant 0 4)]).exec s=some m := rfl
    simp only [setup,Script.exec,pre,Option.bind_some]
    simpa [m,s,t,Store.put,Function.update] using flag_exec P (s:=m) (by simp [m,Store.put,Function.update])
  obtain ⟨setupRun,size⟩ := (setup P).sound 2 work
  obtain ⟨u,tail,final,ret0,ret1⟩ := run P (of_nodes P entries bases tags alive) e t.reg
    (by simp [t,m,s,Store.put,Function.update]) (by simp [t,m,s,Store.put,Function.update])
    (by simp [t,m,s,Store.put,Function.update]) (by simp [t,m,s,Store.put,Function.update]) (by simp [t,Store.put])
  have full := Routine.seq_runs 2 setupRun tail
  refine ⟨u,full.mono ?_ ?_,final,ret0,ret1⟩
  · change 7+1+(15*entries.length+1)≤15*entries.length+9
    omega
  · change max s.size t.size≤s.size
    rw [size,max_self]

/-- A pair shared by several shells is written repeatedly with the same
original tag. An untouched address keeps its caller field. -/
theorem stamped {entries : List (ℕ×ℕ)} (e : Extra 1) {a tag : ℕ}
    (agree : ∀t,(a,t)∈entries → t=tag) (prior : e a 0=.ptr tag ∨ (a,tag)∈entries) :
    entries.foldl put e a 0=.ptr tag := by
  induction entries generalizing e with
  | nil => simpa using prior
  | cons next rest ih =>
    obtain ⟨k,t⟩ := next
    apply ih _ (fun t m => agree t (List.mem_cons_of_mem _ m))
    by_cases eq : k=a
    · subst k
      have right := agree t List.mem_cons_self
      left;simp [put,right]
    · refine prior.elim (fun h => .inl ?_) (fun h => .inr ?_)
      · simp [put,Ne.symm eq,h]
      · exact (List.mem_cons.mp h).resolve_left (fun e => eq (congrArg Prod.fst e).symm)

end DCH.Parametric.Ticket.Native.Stamp
