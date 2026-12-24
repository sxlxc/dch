module

public import DCH.Merger.Machine.BridgeRequestQueue
public import DCH.Merger.Machine.TableDamage
public import DCH.Machine.RecordFields

/-! Reverse incidence on an appended field. Each public handle heads the
list of events ending there. Each event row uses its own appended word
as the link in that list. The original streams and public routing fields
remain available during initialization and retrieval. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

abbrev Index := ℕ → Word
abbrev WideMem := Store R 10
abbrev WideCode := Script R 10
def place (h : Storage) (idx : Index) := RecordFields.heap (K := 1) (fun a _ => idx a) h
def attach (idx : Index) (row owner : ℕ) := Function.update (Function.update idx row (idx owner)) owner (.ptr row)
def rightField (rev : Bool) : Fin 9 := if rev then 2 else 3

private theorem updateHeap {h : Storage} {i : ℕ} {r : Fin 9 → Word} (lk : h.lookup i = some r)
    (idx : Index) (v : Word) :
    place h (Function.update idx i v) =
      (place h idx).insert i (Function.update (RecordFields.extend r (fun _ : Fin 1 => idx i)) 9 v) := by
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j = i
  · subst j
    simp only [place,RecordFields.lookup,lk,Option.map_some,Finmap.lookup_insert,Function.update_self,Option.some.injEq]
    funext f
    refine Fin.addCases (m := 9) (n := 1) (fun a => ?_) (fun a => ?_) f
    · have ne : Fin.castAdd 1 a ≠ (9 : Fin 10) := fun eq => by have hx := congrArg Fin.val eq; simp at hx; omega
      simp [Function.update_of_ne ne]
    · have e : a = 0 := Subsingleton.elim ..
      subst a
      rfl
  · simp [place,Finmap.lookup_insert_of_ne _ eq,Function.update_of_ne eq]

theorem readOld {h : Storage} {idx : Index} {s : WideMem} (hp : s.heap = place h idx)
    {b dst : Reg} {a f v} (ptr : s.reg b = .ptr a) (rd : read h a f = some v) :
    (load b (Fin.castAdd 1 f) dst : WideCode).exec s = some (s.put dst v) := by
  obtain ⟨r,lk,val⟩ := fetch rd
  simp [load,Script.exec,Atom.exec,ptr,hp,place,lk,val]

theorem readIndex {h : Storage} {idx : Index} {s : WideMem} (hp : s.heap = place h idx)
    {b dst : Reg} {a} (ptr : s.reg b = .ptr a) (live : a ∈ h.keys) :
    (load b 9 dst : WideCode).exec s = some (s.put dst (idx a)) := by
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  simp [load,Script.exec,Atom.exec,ptr,hp,place,lk,show RecordFields.extend r (fun _ : Fin 1 => idx a) 9 = idx a from RecordFields.last _ _ 0]

theorem writeIndex {h : Storage} {idx : Index} {s : WideMem} (hp : s.heap = place h idx)
    {b src : Reg} {a} (ptr : s.reg b = .ptr a) (live : a ∈ h.keys) :
    (Script.atom (.write b 9 src) : WideCode).exec s =
      some {s with heap := place h (Function.update idx a (s.reg src))} := by
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  rw [updateHeap lk]
  simp [Script.exec,Atom.exec,ptr,hp,place,lk]

def check : WideCode := .branch (.equal 36 5) (set 37 0) (set 37 1)
def insertRow (rev : Bool) : WideCode :=
  .seq (load 36 (Fin.castAdd 1 (rightField rev)) 30) (.seq (load 30 9 31)
    (.seq (.atom (.write 36 9 31)) (.atom (.write 30 9 36))))
def step (rev : Bool) (link : Fin 9 := 1) : WideCode := .seq (insertRow rev) (.seq (load 36 (Fin.castAdd 1 link) 36) check)
def walk (rev : Bool) (link : Fin 9 := 1) : Routine R 10 := .repeatWhile (.less 19 37) 5 ((step rev link).code 5)
def buildIndex (rev : Bool) (link : Fin 9 := 1) : Routine R 10 := .seq 5 (check.code 5) (walk rev link)

private theorem checked (s : WideMem) :
    check.exec s = some (s.put 37 (.scalar (if s.reg 36 = s.reg 5 then 0 else 1))) := by
  by_cases e : s.reg 36 = s.reg 5 <;> simp [check,Script.exec,Comparison.target,e,set,assign,Atom.exec,Assignment.eval]

private theorem step_exec (rev : Bool) (link : Fin 9) (s : WideMem) {h : Storage} {idx : Index} {i dest : ℕ} {nxt : Word}
    (hp : s.heap = place h idx) (pos : s.reg 36 = .ptr i) (nil_ : s.reg 5 = .nil)
    (right : read h i (rightField rev) = some (.ptr dest)) (live : dest ∈ h.keys)
    (next : read h i link = some nxt) :
    ∃ t, (step rev link).exec s = some t ∧ t.heap = place h (attach idx i dest) ∧
      t.reg 36 = nxt ∧ t.reg 37 = .scalar (if nxt = .nil then 0 else 1) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k = s.reg k := by
  obtain ⟨_,lk,_⟩ := fetch right
  have ri : i ∈ h.keys := Finmap.mem_of_lookup_eq_some lk
  let u := s.put 30 (.ptr dest)
  let v := u.put 31 (idx dest)
  let a : WideMem := {v with heap := place h (Function.update idx i (idx dest))}
  let b : WideMem := {a with heap := place h (attach idx i dest)}
  let c := b.put 36 nxt
  have r1 : (load 36 (Fin.castAdd 1 (rightField rev)) 30 : WideCode).exec s = some u := readOld hp pos right
  have r2 : (load 30 9 31 : WideCode).exec u = some v := readIndex (s := u) (b := 30) hp (by simp [u,Store.put]) live
  have w1 : (Script.atom (.write 36 9 31) : WideCode).exec v = some a := writeIndex (s := v) (src := 31) hp pos ri
  have w2 : (Script.atom (.write 30 9 36) : WideCode).exec a = some b := by
    have wr := writeIndex (s := a) (src := 36) (b := 30) rfl (show a.reg 30 = .ptr dest by simp [a,v,u,Store.put]) live
    change _ = some {a with heap := place h (Function.update (Function.update idx i (idx dest)) dest (.ptr i))}
    rwa [show a.reg 36 = .ptr i from pos] at wr
  have rn : (load 36 (Fin.castAdd 1 link) 36 : WideCode).exec b = some c := readOld (s := b) (b := 36) (dst := 36) rfl (show b.reg 36 = .ptr i from pos) next
  have ck := checked c
  have nc : c.reg 36 = nxt := by simp [c,Store.put]
  have sn : c.reg 5 = .nil := nil_
  refine ⟨c.put 37 (.scalar (if nxt = .nil then 0 else 1)),?_,rfl,rfl,rfl,?_⟩
  · have ins : (insertRow rev).exec s = some b := by
      unfold insertRow
      rw [Script.exec,r1,Option.bind_some,Script.exec,r2,Option.bind_some,Script.exec,w1,Option.bind_some,w2]
    unfold step
    rw [Script.exec,ins,Option.bind_some,Script.exec,rn,Option.bind_some,ck,nc,sn]
  · intro k n30 n31 n36 n37
    exact (Function.update_of_ne n37 ..).trans ((Function.update_of_ne n36 ..).trans
      ((Function.update_of_ne n31 ..).trans (Function.update_of_ne n30 ..)))

def extendIndex (idx : Index) (dest : Tagged → ℕ) (rows : List (ℕ × Tagged)) :=
  rows.foldl (fun t q => attach t q.1 (dest q.2)) idx

private theorem walk_runs (rev : Bool) (link : Fin 9) (h : Storage) (dest : Tagged → ℕ) (cs : List (ℕ × Tagged))
    (stream : Links h link (cs.map Prod.fst) .nil)
    (partners : ∀ q ∈ cs, read h q.1 (rightField rev) = some (.ptr (dest q.2)) ∧ dest q.2 ∈ h.keys)
    (s : WideMem) (idx : Index) (hp : s.heap = place h idx) (nil_ : s.reg 5 = .nil)
    (zero : s.reg 19 = .scalar 0) (cursor : s.reg 36 = nextAt (cs.map Prod.fst) .nil)
    (flag : s.reg 37 = .scalar (if s.reg 36 = .nil then 0 else 1)) :
    ∃ t, (walk rev link).Runs s t (18 * cs.length + 1) s.size ∧ t.heap = place h (extendIndex idx dest cs) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k = s.reg k := by
  induction cs generalizing s idx with
  | nil =>
    have no : (Comparison.less 19 37).target s = some false := by
      simp [Comparison.target,zero,flag,cursor,nextAt]
    exact ⟨s,by simpa [walk] using Routine.while_done (reg := 5) (body := (step rev link).code 5) no,hp,fun _ _ _ _ _ => rfl⟩
  | cons q cs ih =>
    have ptr : s.reg 36 = .ptr q.1 := cursor
    have go : (Comparison.less 19 37).target s = some true := by norm_num [Comparison.target,zero,flag,ptr]
    have pr := partners q List.mem_cons_self
    obtain ⟨u,act,heap,cur,fl,frame⟩ := step_exec rev link s hp ptr nil_ pr.1 pr.2 stream.1
    obtain ⟨t,tail,heap',final⟩ := ih stream.2 (fun r hr => partners r (.tail _ hr)) u _ heap
      ((frame 5 (by decide) (by decide) (by decide) (by decide)).trans nil_)
      ((frame 19 (by decide) (by decide) (by decide) (by decide)).trans zero) cur (by rw [cur];exact fl)
    have cap : (step rev link).cost ≤ 16 := by simp [step,insertRow,check,load,set,assign,Script.cost]
    have size : u.size = s.size := by simp [Store.size,hp,heap,place]
    refine ⟨t,(Routine.while_step go (Script.sound _ 5 act).1 tail).mono (by simp;omega) (by simp [size]),
      heap',fun k a b c d => (final k a b c d).trans (frame k a b c d)⟩

theorem initialize_linked (rev : Bool) (link : Fin 9) (h : Storage) (dest : Tagged → ℕ) (cs : List (ℕ × Tagged))
    (stream : Links h link (cs.map Prod.fst) .nil)
    (partners : ∀ q ∈ cs, read h q.1 (rightField rev) = some (.ptr (dest q.2)) ∧ dest q.2 ∈ h.keys)
    (s : WideMem) (idx : Index) (hp : s.heap = place h idx) (nil_ : s.reg 5 = .nil)
    (zero : s.reg 19 = .scalar 0) (cursor : s.reg 36 = nextAt (cs.map Prod.fst) .nil) :
    ∃ t, (buildIndex rev link).Runs s t (18 * cs.length + 4) s.size ∧ t.heap = place h (extendIndex idx dest cs) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k = s.reg k := by
  let v := s.put 37 (.scalar (if s.reg 36 = s.reg 5 then 0 else 1))
  obtain ⟨t,run,heap,frame⟩ := walk_runs rev link h dest cs stream partners v idx hp nil_ zero cursor
    (by simp [v,Store.put,Function.update,nil_])
  refine ⟨t,(Routine.seq_runs 5 (Script.sound _ 5 (checked s)).1 run).mono ?_ (max_self _).le,heap,
    fun k a b c d => (frame k a b c d).trans (Function.update_of_ne d ..)⟩
  change 2 + 1 + (18 * cs.length + 1) ≤ _
  omega

theorem stream_links (rev : Bool) {h : Storage} (cs : List (ℕ × Tagged))
    (stream : Incidence.Stream h (EventPacket.slots rev cs)) : Links h 1 (cs.map Prod.fst) .nil := by
  induction cs with
  | nil => trivial
  | cons q cs ih =>
    refine ⟨?_,ih stream.2.2⟩
    cases cs <;> exact stream.2.1

theorem initialize_runs (rev : Bool) (h : Storage) (dest : Tagged → ℕ) (cs : List (ℕ × Tagged))
    (stream : Incidence.Stream h (EventPacket.slots rev cs))
    (partners : ∀ q ∈ cs, read h q.1 (rightField rev) = some (.ptr (dest q.2)) ∧ dest q.2 ∈ h.keys)
    (s : WideMem) (idx : Index) (hp : s.heap = place h idx) (nil_ : s.reg 5 = .nil)
    (zero : s.reg 19 = .scalar 0) (cursor : s.reg 36 = Incidence.head (EventPacket.slots rev cs)) :
    ∃ t, (buildIndex rev).Runs s t (18 * cs.length + 4) s.size ∧ t.heap = place h (extendIndex idx dest cs) ∧
      ∀ k : Reg, k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 37 → t.reg k = s.reg k := by
  apply initialize_linked rev 1 h dest cs (stream_links rev cs stream) partners s idx hp nil_ zero
  cases cs <;> exact cursor

def bucket (cs : List (ℕ × Tagged)) (dest : Tagged → ℕ) (key : ℕ) :=
  ((cs.filter (fun q => dest q.2 = key)).map Prod.fst).reverse

def Follows (idx : Index) : List ℕ → Prop
  | [] => True
  | a :: as => idx a = nextAt as .nil ∧ Follows idx as

theorem Follows.copy {idx idx' : Index} {xs : List ℕ} (ok : Follows idx xs)
    (same : ∀ i ∈ xs, idx' i = idx i) : Follows idx' xs := by
  induction xs with
  | nil => trivial
  | cons i is ih => exact ⟨(same i List.mem_cons_self).trans ok.1,ih ok.2 (fun a h => same a (.tail _ h))⟩

theorem bucket_sub (cs : List (ℕ × Tagged)) (dest : Tagged → ℕ) (key : ℕ) :
    bucket cs dest key ⊆ cs.map Prod.fst :=
  fun _ h => ((List.filter_sublist ..).map Prod.fst).subset (List.mem_reverse.mp h)

theorem bucket_links (cs : List (ℕ × Tagged)) (dest : Tagged → ℕ) (key : ℕ)
    (unique : (cs.map Prod.fst).Nodup) (off : key ∉ cs.map Prod.fst)
    (apart : ∀ q ∈ cs, dest q.2 ∉ cs.map Prod.fst) :
    let idx := extendIndex (fun _ => .nil) dest cs
    idx key = nextAt (bucket cs dest key) .nil ∧ Follows idx (bucket cs dest key) := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨rfl,trivial⟩
  | append_singleton cs q ih =>
    have nd : (cs.map Prod.fst).Nodup ∧ q.1 ∉ cs.map Prod.fst := by
      have parts := List.nodup_append.mp (show ((cs.map Prod.fst) ++ [q.1]).Nodup by simpa using unique)
      exact ⟨parts.1,fun hx => parts.2.2 q.1 hx q.1 List.mem_cons_self rfl⟩
    have keep {i} (h : i ∉ (cs ++ [q]).map Prod.fst) : i ∉ cs.map Prod.fst :=
      fun m => h (by simpa using Or.inl (b := i = q.1) m)
    have destOff := apart q (by simp)
    have dk := keep destOff
    have dr : q.1 ≠ dest q.2 := fun eq => destOff (by simp [eq])
    have kr : key ≠ q.1 := fun eq => off (by simp [eq])
    let prev := extendIndex (fun _ => .nil) dest cs
    have eqIdx : extendIndex (fun _ => .nil) dest (cs ++ [q]) = attach prev q.1 (dest q.2) := by simp [extendIndex,prev]
    rw [eqIdx]
    obtain ⟨head,tail⟩ := ih nd.1 (keep off) (fun e he => keep (apart e (List.mem_append_left _ he)))
    have old : Follows (attach prev q.1 (dest q.2)) (bucket cs dest key) := tail.copy (by
      intro i hi
      have m := bucket_sub cs dest key hi
      have ni : i ≠ q.1 := fun eq => nd.2 (eq ▸ m)
      have no : i ≠ dest q.2 := fun eq => dk (eq ▸ m)
      simp [attach,Function.update_of_ne ni,Function.update_of_ne no,prev])
    by_cases choose : dest q.2 = key
    · rw [show bucket (cs ++ [q]) dest key = q.1 :: bucket cs dest key by simp [bucket,choose]]
      refine ⟨by simp [attach,choose,nextAt],?_,old⟩
      rw [attach,Function.update_of_ne dr,Function.update_self,choose]
      exact head
    · rw [show bucket (cs ++ [q]) dest key = bucket cs dest key by simp [bucket,choose]]
      exact ⟨by simpa [attach,Function.update_of_ne (Ne.symm choose),Function.update_of_ne kr,prev] using head,old⟩

def buildBoth : Routine R 10 :=
  .seq 5 (buildIndex false) (.seq 5 ((assign (.copy 38 36) : WideCode).code 5) (buildIndex true))

theorem table_ports {I : Inputs} {h : Storage} {out : List ℕ} (t : CreationTables I h out)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) (rev : Bool) :
    let cs := if rev then t.incoming else t.outgoing
    ∀ q ∈ cs, read h q.1 (rightField rev) = some (.ptr (t.routing.loc (RequestQueue.partner I q.2).2)) ∧
      t.routing.loc (RequestQueue.partner I q.2).2 ∈ h.keys := by
  let cs := if rev then t.incoming else t.outgoing
  have order : cs.map Prod.snd = EventLinks.direction (UpperChain I.left.toFinset) (UpperChain I.right.toFinset) rev := by
    rw [← ok.1,← ok.2]; cases rev <;> first | exact t.leftOrder | exact t.rightOrder
  have simple : (cs.map Prod.snd).Nodup := order ▸ direction_nodup gp ex rev
  dsimp only
  intro q hq
  have label : q.2 ∈ EventLinks.direction (UpperChain I.left.toFinset) (UpperChain I.right.toFinset) rev :=
    order ▸ List.mem_map_of_mem (f := Prod.snd) hq
  obtain ⟨gen,dir⟩ := ((direction_spec gp ex rev).1 q.2).mp label
  obtain ⟨i,mem,l,r,adj,mix,span,links⟩ := (t.records q.2).mp gen
  rw [dir] at mem links
  have id : (i,q.2) = q := List.inj_on_of_nodup_map simple mem hq rfl
  have found := RequestQueue.partner_spec ok gp ex (((eventSet_spec ok gp ex).1 q.2).mpr gen)
  have eq := event_edge_unique upperVertex_x_injective adj found.1 q.2.tag span found.2.1
  have same : r = (RequestQueue.partner I q.2).2 := congrArg Prod.snd eq
  obtain ⟨row,_,_,lk,_⟩ := t.routing.rows r (mem_upperChain.mpr adj.2.1)
  rw [←same]
  refine ⟨?_,Finmap.mem_of_lookup_eq_some lk⟩
  rw [←congrArg Prod.fst id]
  cases rev <;> first | exact links.1 | exact links.2

/-- Build the whole geometric reverse index on the event rows returned by
creation. Only the appended words change. -/
theorem build_tables {I : Inputs} {h : Storage} {out : List ℕ} (tab : CreationTables I h out)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) (s : WideMem)
    (initial : s.heap = place h (fun _ => .nil))
    (nil_ : s.reg 5 = .nil) (zero : s.reg 19 = .scalar 0)
    (front : s.reg 36 = Incidence.head (EventPacket.slots false tab.outgoing))
    (back : s.reg 38 = Incidence.head (EventPacket.slots true tab.incoming)) :
    let cs := tab.outgoing ++ tab.incoming
    let dest := fun z => tab.routing.loc (RequestQueue.partner I z).2
    ∃ u, buildBoth.Runs s u (18 * (tab.outgoing.length + tab.incoming.length) + 11) s.size ∧
      u.heap = place h (extendIndex (fun _ => .nil) dest cs) := by
  let dest := fun z => tab.routing.loc (RequestQueue.partner I z).2
  obtain ⟨v,first,heap,regs⟩ := initialize_runs false h dest tab.outgoing tab.forwardStream
    (table_ports tab ok gp ex false) s _ initial nil_ zero front
  let w := v.put 36 (v.reg 38)
  have cp : (assign (.copy 38 36) : WideCode).exec v = some w := rfl
  obtain ⟨u,last,final,_⟩ := initialize_runs true h dest tab.incoming tab.backwardStream
    (table_ports tab ok gp ex true) w _ heap ((regs _ (by decide) (by decide) (by decide) (by decide)).trans nil_)
    ((regs _ (by decide) (by decide) (by decide) (by decide)).trans zero)
    ((regs _ (by decide) (by decide) (by decide) (by decide)).trans back)
  have run := Routine.seq_runs 5 first (Routine.seq_runs 5 (Script.sound _ 5 cp).1 last)
  have sz : v.size = s.size := by simp [Store.size,initial,heap,place]
  refine ⟨u,run.mono ?_ (by change max s.size (max v.size v.size) ≤ _; simp [sz]),?_⟩
  · change 18 * _ + 4 + 1 + (1 + 1 + (18 * _ + 4)) ≤ _
    omega
  · simpa [extendIndex,List.foldl_append] using final

end DCH.Merger.Physical.BridgeCode.EventIndex
