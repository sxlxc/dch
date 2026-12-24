module

public import DCH.Merger.Machine.LostEqualityIndex

/-! A single native sweep installs (or retires) the inward equality slots
for an arbitrary contiguous list of historical site cells. Forward cells
have a null left-boundary field. Reversed cells name their two boundary
records; their source-edge tests and writes cost constant time per cell. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode
open scoped Classical

structure SiteRow where
  addr : ℕ
  ends : Option (EndRow × EndRow)

def rowHead (xs : List SiteRow) := name (xs.head?.map SiteRow.addr)

def SiteRow.Stored (s : SiteRow) (h : Storage) (next : Word) : Prop :=
  read h s.addr 1=some next ∧
  read h s.addr 0=some (name (s.ends.map (fun es => es.1.addr))) ∧
  ∀ a b, s.ends=some (a,b) → read h s.addr 2=some (.ptr b.addr) ∧ a.Stored h ∧ b.Stored h

def Stream (h : Storage) : List SiteRow → Prop
  | [] => True
  | v::vs => v.Stored h (rowHead vs) ∧ Stream h vs

structure Frame (rooms : Set ℕ) (h k : Storage) : Prop where
  keys : k.keys=h.keys
  keep : ∀ i f, i∉rooms ∨ f.val<4 ∨ 7<f.val → read k i f=read h i f

theorem Frame.ident (rooms : Set ℕ) (h : Storage) : Frame rooms h h := ⟨rfl,fun _ _ _ => rfl⟩

theorem Frame.then_ {P h k n} (a : Frame P h k) (b : Frame P k n) : Frame P h n :=
  ⟨b.keys.trans a.keys,fun i f ok => (b.keep i f ok).trans (a.keep i f ok)⟩

theorem paint_frame (P : Set ℕ) (h : Storage) (room : Point→ℕ) (side right : Bool)
    (e other : EndRow) (w : Word) (private_ : ∀ q,room q∈P) :
    Frame P h (paint h room side right e other w) := by
  unfold paint
  split
  · exact Frame.ident _ _
  · rename_i q _
    refine ⟨set_keys ..,?_⟩
    intro i f ok
    apply SharedHandle.read_set_other
    rcases ok with off | lo | hi
    · exact .inl (fun eq => off (eq ▸ private_ _))
    · exact .inr (fun eq => by rw [eq] at lo;cases side <;> cases right <;> contradiction)
    · exact .inr (fun eq => by rw [eq] at hi;cases side <;> cases right <;> contradiction)

theorem Frame.endRow {P h k} (f : Frame P h k) {e : EndRow} (off : e.addr∉P) (r : e.Stored h) : e.Stored k := by
  obtain ⟨den,pos,num,div⟩ := r.column
  exact ⟨⟨den,pos,(f.keep _ _ (.inl off)).trans num,(f.keep _ _ (.inl off)).trans div⟩,
    fun d => (f.keep _ _ (.inl off)).trans (r.shells d)⟩

theorem Frame.route {P h k} (f : Frame P h k) {loc room} {q : Cell} (off : loc q.point∉P)
    (r : Routing h loc room q) : Routing k loc room q := by
  refine ⟨⟨(f.keep _ 0 (.inr (.inl (by decide)))).trans r.payload.1,
    SharedHandle.base_copy r.payload.2 (fun i hi => f.keep _ i (.inr (.inl (by rcases hi with rfl|rfl <;> decide))))⟩,
    (f.keep _ 2 (.inr (.inl (by decide)))).trans r.backlink,(f.keep _ _ (.inl off)).trans r.target,f.keys ▸ r.live⟩

def SiteRow.Private (v : SiteRow) (P : Set ℕ) := ∀ a b, v.ends=some (a,b) → a.addr∉P ∧ b.addr∉P

theorem Frame.row {P h k} (f : Frame P h k) {v : SiteRow} {next} (off : v.Private P) (r : v.Stored h next) :
    v.Stored k next := by
  refine ⟨(f.keep _ 1 (.inr (.inl (by decide)))).trans r.1,(f.keep _ 0 (.inr (.inl (by decide)))).trans r.2.1,?_⟩
  intro a b yes
  obtain ⟨rd,ra,rb⟩ := r.2.2 a b yes
  exact ⟨(f.keep _ 2 (.inr (.inl (by decide)))).trans rd,f.endRow (off _ _ yes).1 ra,f.endRow (off _ _ yes).2 rb⟩

theorem Frame.stream {P h k} (f : Frame P h k) {xs} (off : ∀ v∈xs,SiteRow.Private v P) (st : Stream h xs) : Stream k xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨f.row (off _ List.mem_cons_self) st.1,ih (fun v hv => off v (.tail _ hv)) st.2⟩

def value (retire : Bool) : Reg := if retire then 44 else 42
def output (retire : Bool) (e : EndRow) : Word := if retire then .nil else .ptr e.addr

def startSide (reverse : Bool) : Code := if reverse then
  .seq (load 52 2 42) (load 52 0 43) else .seq (load 52 0 42) (load 52 2 43)

def writeSide (side right retire : Bool) : Routine R F :=
  .seq 5 ((startSide (!right)).code 5) ((update side right (value retire)).code 5)

def safe (i : Reg) := i∉([42,43,45,46,47,48] : List Reg)

theorem side_runs (s : Mem) (side right retire : Bool) {v : SiteRow} {next} (ready : v.Stored s.heap next)
    {a b : EndRow} (both : v.ends=some (a,b)) (atRow : s.reg 52=.ptr v.addr) (nil_ : s.reg 44=.nil)
    {loc room} (ar : ∀ ab∈a.edge,Routing s.heap loc room ab.1 ∧ Routing s.heap loc room ab.2)
    (br : ∀ ab∈b.edge,Routing s.heap loc room ab.1 ∧ Routing s.heap loc room ab.2) :
    let e := if right then a else b
    let other := if right then b else a
    ∃ t,(writeSide side right retire).Runs s t 26 s.size ∧ t.heap=paint s.heap room side right e other (output retire e) ∧
      ∀ i, safe i → t.reg i=s.reg i := by
  dsimp only
  have left : read s.heap v.addr 0=some (.ptr a.addr) := by simpa [both,name] using ready.2.1
  obtain ⟨rb,storedA,storedB⟩ := ready.2.2 a b both
  let e := if right then a else b
  let other := if right then b else a
  let m := (s.put 42 (.ptr e.addr)).put 43 (.ptr other.addr)
  have start : (startSide (!right)).exec s=some m := by
    cases right <;> simp only [startSide,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,Script.exec,e,other,m,
      read_exec (s:=s) (d:=42) atRow left,read_exec (s:=s) (d:=42) atRow rb,Option.bind_some,
      read_exec (s:=s.put 42 (.ptr a.addr)) (b:=52) (d:=43) atRow rb,
      read_exec (s:=s.put 42 (.ptr b.addr)) (b:=52) (d:=43) atRow left]
  have eStored : e.Stored m.heap := by cases right <;> assumption
  have otherStored : other.Stored m.heap := by cases right <;> assumption
  have paths : ∀ pair∈e.edge,Routing m.heap loc room pair.1 ∧ Routing m.heap loc room pair.2 := by cases right <;> assumption
  obtain ⟨t,clock,heap,keep⟩ := update_exec m side right (value retire) e other eStored otherStored.column rfl rfl nil_ paths
    (by cases retire <;> decide)
  have val : m.reg (value retire)=output retire e := by cases retire <;> first | rfl | exact nil_
  have all := Routine.seq_runs 5 ((startSide (!right)).sound 5 start).1 clock
  refine ⟨t,all.mono (by norm_num [startSide,Script.cost,load]; split <;> rfl) (by change max s.size s.size≤s.size; exact max_self _ |>.le),?_,?_⟩
  · rw [heap,val];rfl
  · intro i h
    simp only [safe,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    rw [keep i (by simp [h])]
    simp [m,Store.put,h]

def contents (h : Storage) (loc room : Point→ℕ) (v : SiteRow) : Prop :=
  ∀ a b, v.ends=some (a,b) → ∀ e∈([a,b] : List EndRow),∀ pair∈e.edge,
    Routing h loc room pair.1 ∧ Routing h loc room pair.2

def paintSite (h : Storage) (room : Point→ℕ) (side retire : Bool) (v : SiteRow) :=
  match v.ends with
  | none => h
  | some (a,b) => paint (paint h room side true a b (output retire a)) room side false b a (output retire b)

def visit (side retire : Bool) : Routine R F :=
  .seq 5 ((load 52 0 42 : Code).code 5)
    (.branch (.equal 42 44) (.skip R F) (.seq 5 (writeSide side true retire) (writeSide side false retire)))

theorem visit_runs {P : Set ℕ} (s : Mem) (side retire : Bool) {v : SiteRow} {next} (stored : v.Stored s.heap next)
    (off : v.Private P) {loc room} (route : contents s.heap loc room v) (private_ : ∀ q,room q∈P)
    (public_ : ∀ q,loc q∉P) (cur : s.reg 52=.ptr v.addr) (nil_ : s.reg 44=.nil) :
    ∃ t,(visit side retire).Runs s t 56 s.size ∧ t.heap=paintSite s.heap room side retire v ∧ Frame P s.heap t.heap ∧
      ∀ i,safe i → t.reg i=s.reg i := by
  let z := s.put 42 (name (v.ends.map (fun es => es.1.addr)))
  have load_ : (load 52 0 42 : Code).exec s=some z := read_exec cur stored.2.1
  have start := ((load 52 0 42 : Code).sound 5 load_).1
  have stay (i : Reg) (h : safe i) : z.reg i=s.reg i := by
    have ne : i≠42 := fun eq => h (by simp [eq]);simp [z,Store.put,ne]
  cases bnd : v.ends with
  | none =>
    have test : (Comparison.equal 42 44).target z=some true := by simp [z,Store.put,name,bnd,Comparison.target,nil_]
    have tail_ := Routine.branch_runs (Q:=Routine.seq 5 (writeSide side true retire) (writeSide side false retire)) test (Routine.skip_runs z)
    exact ⟨z,(Routine.seq_runs 5 start tail_).mono (by decide) (by change max s.size (max s.size s.size)≤s.size;simp),
      by simp [paintSite,bnd,z,Store.put],Frame.ident _ _,stay⟩
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have test : (Comparison.equal 42 44).target z=some false := by simp [z,Store.put,name,bnd,Comparison.target,nil_]
    have hA := route a b bnd a (by simp)
    have hB := route a b bnd b (by simp)
    obtain ⟨u,one,hu,hold⟩ := side_runs z side true retire stored bnd cur nil_ hA hB
    have fr : Frame P s.heap u.heap := hu ▸ paint_frame P _ _ _ _ _ _ _ private_
    obtain ⟨t,two,ht,end_⟩ := side_runs u side false retire (fr.row off stored) bnd
      ((hold 52 (by unfold safe;decide)).trans cur) ((hold 44 (by unfold safe;decide)).trans nil_)
      (fun ab h => ⟨fr.route (public_ _) (hA ab h).1,fr.route (public_ _) (hA ab h).2⟩)
      (fun ab h => ⟨fr.route (public_ _) (hB ab h).1,fr.route (public_ _) (hB ab h).2⟩)
    have done_ := Routine.seq_runs 5 start (Routine.branch_runs (P:=Routine.skip R F) test (Routine.seq_runs 5 one two))
    have size : u.size=s.size := congrArg Finset.card fr.keys
    refine ⟨t,done_.mono (by decide) (by change max s.size (max s.size (max s.size u.size))≤_;rw [size];simp),?_,
      fr.then_ (ht ▸ paint_frame P _ _ _ _ _ _ _ private_),fun i hi => (end_ _ hi).trans ((hold _ hi).trans (stay _ hi))⟩
    rw [ht,hu];simp [paintSite,bnd,z,Store.put]

def check : Code := .branch (.equal 52 44) (set 53 0) (set 53 1)
def go : Comparison R := .less 54 53
def flag (s : Mem) := s.reg 53=.scalar (if s.reg 52=s.reg 44 then 0 else 1)

private theorem checked (s : Mem) : check.exec s=some (s.put 53 (.scalar (if s.reg 52=s.reg 44 then 0 else 1))) := by
  by_cases h : s.reg 52=s.reg 44 <;> simp [check,Script.exec,Comparison.target,h,BridgeCode.set,assign,Atom.exec,Assignment.eval]

def next : Code := .seq (load 52 1 52) check
def step (side retire : Bool) := Routine.seq 5 (visit side retire) (next.code 5)
def loop_ (side retire : Bool) := Routine.repeatWhile go 5 (step side retire)
def sweep (side retire : Bool) := Routine.seq 5 (check.code 5) (loop_ side retire)

def patch (room : Point→ℕ) (side retire : Bool) (xs : List SiteRow) (h : Storage) :=
  xs.foldl (fun k v => paintSite k room side retire v) h

theorem loop_runs (s : Mem) (side retire : Bool) (xs : List SiteRow) (P : Set ℕ) (loc room : Point→ℕ)
    (st : Stream s.heap xs) (private_ : ∀ q,room q∈P) (public_ : ∀ q,loc q∉P)
    (rows : ∀ v∈xs,v.Private P ∧ contents s.heap loc room v)
    (cur : s.reg 52=rowHead xs) (nil_ : s.reg 44=.nil) (zero : s.reg 54=.scalar 0) (f : flag s) :
    ∃ t,(loop_ side retire).Runs s t (63*xs.length+1) s.size ∧
      t.heap=patch room side retire xs s.heap ∧ Frame P s.heap t.heap := by
  induction xs generalizing s with
  | nil =>
    have stop : go.target s=some false := by simp [go,Comparison.target,zero,flag,cur,rowHead,name,nil_] at f ⊢;simp [f]
    exact ⟨s,Routine.while_done stop,rfl,Frame.ident _ _⟩
  | cons v vs ih =>
    have pos : s.reg 52=.ptr v.addr := cur
    have start : go.target s=some true := by simp [flag,pos,nil_] at f;norm_num [go,Comparison.target,zero,f]
    obtain ⟨u,act,heap,fr,hold⟩ := visit_runs s side retire st.1 (rows _ List.mem_cons_self).1
      (rows _ List.mem_cons_self).2 private_ public_ pos nil_
    have hd : u.reg 52=.ptr v.addr := (hold _ (by unfold safe;decide)).trans pos
    have null : u.reg 44=.nil := (hold _ (by unfold safe;decide)).trans nil_
    let k := u.put 52 (rowHead vs)
    let t := k.put 53 (.scalar (if k.reg 52=k.reg 44 then 0 else 1))
    have adv : (load 52 1 52 : Code).exec u=some k := read_exec hd ((fr.keep _ 1 (.inr (.inl (by decide)))).trans st.1.1)
    have walk : next.exec u=some t := by simp only [next,Script.exec,adv,Option.bind_some,checked];rfl
    have trace := Routine.seq_runs 5 act (next.sound 5 walk).1
    have tail : Stream t.heap vs := fr.stream (fun v hv => (rows v (.tail _ hv)).1) st.2
    obtain ⟨last,rest,complete,valid⟩ := ih t tail (fun q h => by
      obtain ⟨off,paths⟩ := rows q (.tail _ h)
      exact ⟨off,fun a b eq e he pair hp => ⟨fr.route (public_ _) (paths a b eq e he pair hp).1,
        fr.route (public_ _) (paths a b eq e he pair hp).2⟩⟩) rfl null ((hold _ (by unfold safe;decide)).trans zero) rfl
    have full := Routine.while_step (reg:=5) start trace rest
    have size : u.size=s.size := congrArg Finset.card fr.keys
    refine ⟨last,full.mono (by change 56+1+4+2+(63*vs.length+1)≤63*(vs.length+1)+1;omega)
      (by change max (max s.size (max s.size u.size)) (max u.size u.size)≤s.size;rw [size];simp),
      ?_,fr.then_ valid⟩
    change last.heap=patch room side retire vs (paintSite s.heap room side retire v)
    rw [←heap];exact complete

theorem sweep_runs (s : Mem) (side retire : Bool) (xs : List SiteRow) (P : Set ℕ) (loc room : Point→ℕ)
    (st : Stream s.heap xs) (private_ : ∀ q,room q∈P) (public_ : ∀ q,loc q∉P)
    (rows : ∀ v∈xs,v.Private P ∧ contents s.heap loc room v)
    (cur : s.reg 52=rowHead xs) (nil_ : s.reg 44=.nil) (zero : s.reg 54=.scalar 0) :
    ∃ t,(sweep side retire).Runs s t (63*xs.length+4) s.size ∧
      t.heap=patch room side retire xs s.heap ∧ Frame P s.heap t.heap := by
  let u := s.put 53 (.scalar (if s.reg 52=s.reg 44 then 0 else 1))
  obtain ⟨t,walk,results⟩ := loop_runs u side retire xs P loc room st private_ public_ rows cur nil_ zero rfl
  have all := Routine.seq_runs 5 (check.sound 5 (checked s)).1 walk
  exact ⟨t,all.mono (by change 2+1+(63*xs.length+1)≤_;omega) (by change max s.size s.size≤_;simp),results⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
