module

public import DCH.Merger.Machine.BridgeRayTable
public import DCH.Merger.Machine.BridgeCaller

/-! Run the four boundary checks from one saved address table. The
result keeps every unaffected heap field, restores caller registers,
and creates at most four new stable equalities. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay Capture
open scoped Classical

def registration : List Ray→Routine (R+R) F
  | [] => .skip (R+R) F
  | i::is => .seq (low 5) (Caller.scopedCall (recordRay i) 5) (registration is)

def registrationTime : List Ray→ℕ
  | [] => 1
  | i::is => Caller.allowance R F+recordCost i+1+registrationTime is

def Foreign (dir : ℕ) (xs : Bool→List Cell) (root : Bool→ℕ) :=
  ∀g,root g≠dir ∧ ∀c∈xs g,c.addr≠dir ∧ c.base≠dir

private theorem liveOf {h : Storage} {i f w} (v : read h i f=some w) : i∈h.keys := Finmap.mem_of_lookup_eq_some (fetch v).choose_spec.1

theorem thread_fields {h k : Storage} {root dir xs} (v : Thread h root xs) (r : root≠dir)
    (priv : ∀c∈xs,c.addr≠dir ∧ c.base≠dir)
    (get : ∀i∈h.keys,i≠dir → ∀f,read k i f=read h i f) : Thread k root xs := by
  have get_ {i f w} (m : read h i f=some w) (n : i≠dir) := (get _ (liveOf m) n _).trans m
  have apart {i} (m : i∈root::xs.map Cell.addr) : i≠dir := by
    rcases List.mem_cons.mp m with rfl|m;exact r
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m;exact (priv _ mc).1
  have links {ys : List ℕ} {f w} (o : Links h f ys w) (sep : ∀i∈ys,i≠dir) : Links k f ys w := by
    induction ys with
    | nil => trivial
    | cons a as ih => exact ⟨get_ o.1 (sep a List.mem_cons_self),ih o.2 (fun j m => sep j (.tail _ m))⟩
  have fw := links v.forward (fun _ m => apart m)
  refine ⟨fw,links v.backward (fun _ m => apart (by simpa using m)),v.unique,build_chain _ fw.2 ?_⟩
  intro c m;obtain ⟨sh,row,lk,x,y⟩ := Chain.hasPayload v.cells m
  have xb : read h c.base 0=some (.scalar c.point.1) := by simp [FingerTree.Code.read,lk,x]
  have yb : read h c.base 1=some (.scalar c.point.2) := by simp [FingerTree.Code.read,lk,y]
  obtain ⟨rr,found,xx⟩ := fetch (get_ xb (priv c m).2)
  exact ⟨get_ sh (priv c m).1,rr,found,xx,by simpa [FingerTree.Code.read,found] using get_ yb (priv c m).2⟩

/-- New records allocated by different boundary probes have different addresses,
including rays of opposite orientation at the same geometric point. -/
def FreshApart (is : List Ray) (old now : Ray→Option RayRow) :=
  ∀i∈is,∀j∈is,i≠j → ∀e∈now i,∀a∈now j,
    choose e.point (old (false,i.2)) (old (true,i.2))=none →
    choose a.point (old (false,j.2)) (old (true,j.2))=none → e.addr≠a.addr

/-- Every allocated row is named in a current directory slot. In
particular, an absent or reused boundary entry allocates nothing. -/
def AllocationCover (before after : Storage) (now : Ray→Option RayRow) :=
  ∀j∈after.keys,j∉before.keys → ∃i,∃e∈now i,e.addr=j

private theorem record_cover {s u : Mem} {o : Option RayRow} {allocate : RayRow→Bool}
    (resident : ∀e∈o,e.Stored u.heap)
    (fresh_ : ∀e∈o,allocate e → e.addr=fresh s)
    (live : s.heap.keys⊆u.heap.keys)
    (size : u.size=s.size+(o.filter allocate).isSome.toNat) {j} (m : j∈u.heap.keys) (absent : j∉s.heap.keys) :
    ∃e∈o,e.addr=j := by
  change u.heap.keys.card=s.heap.keys.card+_ at size
  cases sel : o.filter allocate with
  | none =>
    rw [sel] at size
    have eq := Finset.eq_of_subset_of_card_le live (le_of_eq size)
    exact (absent (eq.symm ▸ m)).elim
  | some e =>
    obtain ⟨hit,yes⟩ := Option.filter_eq_some_iff.mp sel
    have key := liveOf (resident e hit).choose_spec.2.1
    have off : e.addr∉s.heap.keys := by rw [fresh_ e hit yes];exact fresh_unused s
    have sub := Finset.insert_subset key live
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_insert_of_notMem off,size,sel];exact le_rfl)
    exact ⟨e,hit,((Finset.mem_insert.mp (eq.symm ▸ m)).resolve_right absent).symm⟩

theorem registration_run (is : List Ray) (s : Mem) (extra : Reg→Word) (J : Inputs) (gp : GeneralPosition J.points) (dis : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀i,Thread s.heap (roots i) (xs i))
    (pts : ∀i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (hdr : ∀i,s.reg (header i)=.ptr (roots i))
    (dir : ℕ) (private_ : Foreign dir xs roots) (port : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs)
    (old cur : Ray→Option RayRow) (tabs : Backup s old) (archived : Stamped s.heap old) (table : Table s.heap dir cur)
    (resident : Stamped s.heap cur) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(t : Mem) (tmp : Reg→Word) (rows : Ray→Option RayRow),
      (registration is).Runs (s.extend extra) (t.extend tmp) (registrationTime is) (s.size+is.length) ∧
      t.reg=s.reg ∧ t.size≤s.size+is.length ∧ Table t.heap dir rows ∧ Stamped t.heap rows ∧ Directory t.heap dir xs ∧
      (∀i∈is,(rows i).map (directed i.2)=issued J i.1 i.2) ∧ (∀i∉is,rows i=cur i) ∧
      (∀i∈is,∀e∈rows i,∀z∈choose e.point (old (false,i.2)) (old (true,i.2)),e=z) ∧
      (∀i∈is,∀e∈rows i,choose e.point (old (false,i.2)) (old (true,i.2))=none → e.addr∉s.heap.keys) ∧
      FreshApart is old rows ∧
      (is.Nodup → AllocationCover s.heap t.heap rows) ∧
      (∀j∈s.heap.keys,∀f,(j≠dir ∨ ∀i∈is,f≠addressField i) → read t.heap j f=read s.heap j f) := by
  induction is generalizing s extra cur with
  | nil => exact ⟨s,extra,cur,(Routine.skip_runs _).mono (by decide) (by change s.size≤s.size+0;omega),rfl,by simp,table,resident,cache,by simp,by simp,by simp,by simp,by simp [FreshApart],
      fun _ _ m n => (n m).elim,by simp⟩
  | cons i is ih =>
    obtain ⟨u,o,call,tag,ptr,st,known,born,frame_,size⟩ := record_ray s J i gp dis xs roots threads pts hdr dir port cache old tabs archived nil_ zero
    let m : Mem := ⟨s.reg,u.heap⟩
    let rows := Function.update cur i o
    have initial := Caller.scoped_run (recordRay i) 5 extra call
    have oldLive (j) (h : j∈s.heap.keys) : j∈m.heap.keys := by
      obtain ⟨rw,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp h)
      have orig : read s.heap j 8=some (rw 8) := by simp [FingerTree.Code.read,lk]
      have no8 : (8:Fin 9)≠addressField i := by obtain ⟨g,l⟩ := i;cases g <;> cases l <;> decide
      exact liveOf ((frame_ j h 8 (.inr no8)).trans orig)
    have dirLive := liveOf (cache (false,false))
    have apart (j k : Ray) : rayField j≠addressField k := by obtain ⟨a,b⟩ := j;obtain ⟨c,d⟩ := k;cases a <;> cases b <;> cases c <;> cases d <;> decide
    have fingers : Directory m.heap dir xs := fun j => (frame_ _ dirLive _ (.inr (apart j i))).trans (cache j)
    have raise {e : RayRow} (old_ : e.Stored s.heap) : e.Stored m.heap := by
      have neq := row_ne_dir cache old_
      obtain ⟨v,at_,a,b,d⟩ := old_
      have get (f : Fin 9) := frame_ _ (liveOf a) f (.inl neq)
      exact ⟨v,at_,(get _).trans a,(get _).trans b,(get _).trans d⟩
    have slots : Table m.heap dir rows := by
      intro j;by_cases eq : j=i
      · subst j;simpa [rows] using ptr
      · have inj : Function.Injective addressField := by decide
        simpa [rows,eq] using (frame_ _ dirLive _ (.inr (fun he => eq (inj he)))).trans (table j)
    have alive : Stamped m.heap rows := by
      intro j e me;by_cases eq : j=i
      · subst j;exact st e (by simpa [rows] using me)
      · exact raise (resident j e (by simpa [rows,eq] using me))
    have after (g) : Thread m.heap (roots g) (xs g) := thread_fields (threads g) (private_ g).1 (private_ g).2
      (fun j h ne f => frame_ _ h f (.inl ne))
    obtain ⟨t,b,final_,rest,regs,sz,tab,keep,fin,acts,none_,reuse,newborn,distinctNew,cover,fr⟩ := ih m s.reg after hdr port fingers rows tabs (fun j e h => raise (archived j e h)) slots alive nil_ zero
    have step_ := Routine.seq_runs (low 5) initial rest
    have ms : m.size≤s.size+1 := by change u.size≤_;rw [size];cases (o.filter _).isSome <;> simp
    refine ⟨t,b,final_,step_.mono le_rfl (by simp only [List.length_cons];omega),
      regs,by simp only [List.length_cons];omega,tab,keep,fin,?_,?_,?_,?_,?_,?_,?_⟩
    · intro j jm;by_cases next : j∈is;exact acts j next
      obtain rfl := (List.mem_cons.mp jm).resolve_right next;rw [none_ j next];simpa [rows] using tag
    · intro j jm;have ne : j≠i ∧ j∉is := by simpa using jm
      rw [none_ j ne.2];simp [rows,ne.1]
    · intro j jm;by_cases next : j∈is;exact reuse j next
      obtain rfl := (List.mem_cons.mp jm).resolve_right next;rw [none_ j next];simpa [rows] using known
    · intro j jm e em miss live;by_cases next : j∈is
      · exact newborn j next e em miss (oldLive _ live)
      · obtain rfl := (List.mem_cons.mp jm).resolve_right next
        have at_ : e∈o := by simpa [none_ j next,rows] using em
        exact fresh_unused s ((congrArg (fun a => a∈s.heap.keys) (born _ at_ miss)).mp live)
    · intro g mg j mj sep e me a ma eb ab
      have headLive (c : RayRow) (notLater : i∉is) (mc : c∈final_ i) : c.addr∈m.heap.keys := by
        have inHead : c∈o := by simpa [none_ i notLater,rows] using mc
        obtain ⟨_,_,rd,_,_⟩ := st c inHead
        exact liveOf rd
      by_cases gLater : g∈is
      · by_cases jLater : j∈is
        · exact distinctNew g gLater j jLater sep e me a ma eb ab
        · obtain rfl := (List.mem_cons.mp mj).resolve_right jLater
          exact fun eq => newborn g gLater e me eb (eq ▸ headLive a jLater ma)
      · obtain rfl := (List.mem_cons.mp mg).resolve_right gLater
        have later := (List.mem_cons.mp mj).resolve_left (Ne.symm sep)
        exact fun eq => newborn j later a ma ab (eq ▸ headLive e gLater me)
    · intro nd j mj absent
      obtain ⟨away,once⟩ := List.nodup_cons.mp nd
      by_cases prev : j∈m.heap.keys
      · obtain ⟨e,me,eq⟩ := record_cover (s:=s) (u:=u) (allocate:=fun e =>
          (choose e.point (old (false,i.2)) (old (true,i.2))).isNone) st
          (fun e h yes => born e h (Option.isNone_iff_eq_none.mp yes)) (fun _ => oldLive _) size prev absent
        exact ⟨i,e,by simpa [none_ i away,rows] using me,eq⟩
      · exact cover once j mj prev
    · intro j live f safe
      exact (fr _ (oldLive j live) _ (safe.imp_right (fun h k m => h k (.tail _ m)))).trans (frame_ _ live _ (safe.imp_right (fun h => h _ List.mem_cons_self)))

end DCH.Merger.Physical.BridgeCode.RayScan
