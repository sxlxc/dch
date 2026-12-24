module

public import DCH.JoinDelete.JoinVisibility
public import DCH.Machine.Routine
public import DCH.Merger.Machine.CreatedLocators
import Mathlib.Tactic

/-! Reuse the caller-owned output spine of a physical merger as the ordered
input chain for the next level of the Join–Delete tree. Each cell retains the
merger locator in field 3 and receives its stable caller base in field 0. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.MergerOutput
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical
open SharedHandle (Creation.Ready)
open scoped Classical

structure Entry where
  cell : Cell
  locator : ℕ

private def cells (xs : List Entry) := xs.map Entry.cell
private def ids (xs : List Entry) := (cells xs).map Cell.addr

private def Raw (h : Storage) : List Entry → Prop
  | [] => True
  | e::xs => (∃ row, h.lookup e.cell.addr = some row ∧ row 0 = .ptr e.locator ∧ row 1 = head (cells xs)) ∧ Raw h xs

private def Payload (h : Storage) (e : Entry) :=
  FingerTree.Code.read h e.locator 0 = some (.ptr e.cell.base) ∧ Base h e.cell

private theorem raw_copy (xs : List Entry) {h k : Storage} (input : Raw h xs)
    (agree : ∀ a ∈ ids xs, k.lookup a = h.lookup a) : Raw k xs := by
  induction xs with
  | nil => trivial
  | cons e xs ih =>
    obtain ⟨⟨row,lk,loc,next⟩,tail⟩ := input
    exact ⟨⟨row,(agree _ List.mem_cons_self).trans lk,loc,next⟩,ih tail (fun a ha => agree a (.tail _ ha))⟩

theorem erased_lookup (h : Storage) (ns : List ℕ) (a : ℕ) :
    (ns.foldl (fun k i => k.erase i) h).lookup a = if a ∈ ns then none else h.lookup a := by
  induction ns generalizing h with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons,ih,List.mem_cons]
    by_cases e : a = i
    · subst i; simp
    · simp [e,Finmap.lookup_erase_ne]

/-- The cursor initially holds the merger output head in register 2. Save
it in register 0 for the caller while the scan uses register 2 as a cursor. -/
def blocks (b : Fin 4) : Block (Fin 4) := match b.val with
  | 0 => ⟨[.copy 2 0,.clear 1],.go 1⟩
  | 1 => ⟨[],.equal 2 1 3 2⟩
  | 2 => ⟨[.read 2 0 3,.read 3 0 4,.put ⟨2,3,3⟩,.put ⟨2,0,4⟩,.read 2 1 2],.go 1⟩
  | _ => ⟨[],.stop⟩

abbrev At (i : Fin 4) (m : Memory) := state blocks (entry blocks i) m

private theorem scan (xs : List Entry) (m : Memory) (retained : Storage)
    (start : m.regs 2 = head (cells xs)) (null : m.regs 1 = .nil)
    (raw : Raw m.heap xs) (nd : (ids xs).Nodup) (sep : ∀ a ∈ ids xs, a ∉ retained.keys)
    (ext : Extends retained m.heap) (valid : ∀ e ∈ xs, Payload retained e) :
    ∃ n : Memory, Trace (machine blocks) (At 1 m) (At 3 n) (7*xs.length+1) m.heap.keys.card ∧
      n.regs 0 = m.regs 0 ∧ n.regs 9=m.regs 9 ∧ n.heap.keys = m.heap.keys ∧ Chain n.heap 1 (cells xs) ∧
      (∀ e ∈ xs, FingerTree.Code.read n.heap e.cell.addr 3 = some (.ptr e.locator)) ∧
      ∀ a ∉ ids xs, n.heap.lookup a = m.heap.lookup a := by
  induction xs generalizing m with
  | nil =>
    have go := block blocks (b:=1) (dst:=3) (m:=m) (n:=m) rfl
      (by simp [blocks,Jump.target,start,null,cells,head])
    exact ⟨m,by simpa [blocks] using go,rfl,rfl,rfl,trivial,by simp,fun _ _ => rfl⟩
  | cons e xs ih =>
    have cur : m.regs 2 = .ptr e.cell.addr := start
    obtain ⟨⟨row,lk,pointer,next⟩,tail⟩ := raw
    obtain ⟨hr,hl,h0⟩ := fetch (SourceSplice.Extends.read ext (valid e List.mem_cons_self).1)
    obtain ⟨br,bl,bx,by'⟩ := (valid e List.mem_cons_self).2
    have go := block blocks (b:=1) (dst:=2) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,null])
    let row' := Function.update (Function.update row 3 (.ptr e.locator)) 0 (.ptr e.cell.base)
    let n : Memory := ⟨Function.update (Function.update (Function.update m.regs 3 (.ptr e.locator)) 4
      (.ptr e.cell.base)) 2 (head (cells xs)),m.heap.insert e.cell.addr row'⟩
    have work := block blocks (b:=2) (dst:=1) (m:=m) (n:=n)
      (by simp [blocks,runOps,Op.apply,change,cur,lk,pointer,hl,h0,n,row',next,Function.update]) rfl
    have keys : n.heap.keys = m.heap.keys := (insertKeys ..).trans (Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk))
    have away : e.cell.addr ∉ ids xs := (List.nodup_cons.mp nd).1
    have rep : Extends retained n.heap := by
      intro i r hi
      have diff : i ≠ e.cell.addr := fun eq => sep _ List.mem_cons_self (eq ▸ Finmap.mem_of_lookup_eq_some hi)
      exact (Finmap.lookup_insert_of_ne _ diff).trans (ext i r hi)
    have nextRaw := raw_copy xs (k:=n.heap) tail (fun i hi => Finmap.lookup_insert_of_ne _ (fun eq => away (eq ▸ hi)))
    obtain ⟨z,rest,zreg,z9,zkeys,chain,saved,frame⟩ := ih n (by simp [n]) (by simp [n,null]) nextRaw
      (List.nodup_cons.mp nd).2 (fun i hi => sep i (.tail _ hi)) rep (fun q hq => valid q (.tail _ hq))
    have sr : z.heap.lookup e.cell.addr = some row' := (frame _ away).trans (Finmap.lookup_insert ..)
    have baseAway : e.cell.base ∉ ids xs := fun h => sep _ (.tail _ h) (Finmap.mem_of_lookup_eq_some bl)
    have base : Base z.heap e.cell := ⟨br,(frame _ baseAway).trans (rep _ _ bl),bx,by'⟩
    refine ⟨z,?_,by simpa [n] using zreg,by simpa [n,Function.update] using z9,zkeys.trans keys,
      ⟨row',sr,by simp [row'],by simpa [row',cells] using next,base,chain⟩,?_,?_⟩
    · simpa [blocks,Op.allocations,keys,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        (go.then_ work).then_ rest
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | h
      · simp [FingerTree.Code.read,sr,row']
      · exact saved q h
    · intro a ha
      exact (frame _ (fun hx => ha (.tail _ hx))).trans (Finmap.lookup_insert_of_ne _ (fun eq => ha (List.mem_cons.mpr (.inl eq))))

private theorem decode (h retained : Storage) (d : Directory) (loc : Point → ℕ)
    (points : List Point) {w ns} (nodes : Nodes SharedHandle.Creation.program h w ns (points.map loc))
    (valid : ∀ p ∈ points, FingerTree.Code.read retained (loc p) 0 = some (.ptr (d.base p)) ∧
      ∃ r, retained.lookup (d.base p) = some r ∧ r 0 = .scalar p.1 ∧ r 1 = .scalar p.2) :
    ∃ xs : List Entry, ids xs = ns ∧ head (cells xs) = w ∧ (cells xs).map Cell.point = points ∧
      (∀ e ∈ xs, e.locator = loc e.cell.point ∧ e.cell.base = d.base e.cell.point) ∧
      Raw h xs ∧ ∀ e ∈ xs, Payload retained e := by
  induction points generalizing w ns with
  | nil => cases nodes; exact ⟨[],rfl,rfl,rfl,by simp,trivial,by simp⟩
  | cons p ps ih =>
    cases nodes with
    | @cons i _ row is _ lk payload tail =>
      obtain ⟨xs,ix,hd,pts,recs,raw,owned⟩ := ih tail (fun q hq => valid q (.tail _ hq))
      let e : Entry := ⟨⟨i,d.base p,p⟩,loc p⟩
      refine ⟨e::xs,congrArg (i::·) ix,rfl,congrArg (p::·) pts,?_,⟨⟨row,lk,payload,hd.symm⟩,raw⟩,?_⟩
      · exact fun q hq => (List.mem_cons.mp hq).elim (fun eq => eq ▸ ⟨rfl,rfl⟩) (recs q)
      · exact fun q hq => (List.mem_cons.mp hq).elim (fun eq => eq ▸ valid p List.mem_cons_self) (owned q)

private theorem visible_payload {m I dir l r A B es} (ready : SharedHandle.Creation.Ready m I dir l r A B es)
    (d : Directory) (same : ∀ c ∈ A ++ B, c.base = d.base c.point) {p : Point} (visible : p ∈ I.visible) :
    FingerTree.Code.read m.heap (SharedHandle.Alignment.locate es p) 0 = some (.ptr (d.base p)) ∧
    ∃ row, m.heap.lookup (d.base p) = some row ∧ row 0 = .scalar p.1 ∧ row 1 = .scalar p.2 := by
  have src := upperVertices_subset _ (mem_upperChain.mp visible)
  obtain ⟨side,hs⟩ : ∃ side, p ∈ I.side side := (Finset.mem_union.mp src).elim
    (fun ha => ⟨false,List.mem_toFinset.mp ha⟩) (fun hb => ⟨true,List.mem_toFinset.mp hb⟩)
  obtain ⟨v,hv,rfl⟩ := ready.find hs
  obtain ⟨e,he,_,pt,where_⟩ := ready.members hv
  obtain ⟨base,hand⟩ := (ready.refs e he).1
  obtain ⟨owner,q,oc,addr⟩ := hand.owned
  have member : q ∈ (if owner then B else A) := by rw [←ready.side]; exact List.mem_filterMap.mpr ⟨e,he,oc⟩
  have all : q ∈ A ++ B := by cases owner <;> simp_all
  have eq := (hand.rows owner q oc).1.trans pt.symm
  have link := (same q all).trans (congrArg d.base eq)
  obtain ⟨row,lk,x,y⟩ := (hand.rows owner q oc).2.2
  rw [←link,where_]
  exact ⟨addr ▸ hand.primary,row,lk,eq ▸ x,eq ▸ y⟩

/-- The same caller-owned output-spine conversion works after Replace.
It preserves every merger and caller row outside the transferred spine,
so the public locators survive the conversion. -/
def adapter : Routine 10 9 := ⟨_,entry blocks 0,instruction blocks⟩

theorem adapter_runs (m : Store 10 9) (retained : Storage) (d : Directory)
    (points : List Point) (loc : Point→ℕ) (ns : List ℕ)
    (nodes : Nodes SharedHandle.Creation.program m.heap (m.reg 2) ns (points.map loc)) (unique : ns.Nodup)
    (removed : ∀ a,retained.lookup a=if a∈ns then none else m.heap.lookup a)
    (valid : ∀ p∈points,FingerTree.Code.read retained (loc p) 0=some (.ptr (d.base p)) ∧
      ∃ r,retained.lookup (d.base p)=some r ∧ r 0=.scalar p.1 ∧ r 1=.scalar p.2) :
    ∃ n out, adapter.Runs m n (7*points.length+4) m.size ∧ Extends retained n.heap ∧
      n.heap.keys=m.heap.keys ∧ n.reg 0=head out ∧ Chain n.heap 1 out ∧ out.map Cell.point=points ∧
      (∀ c∈out,c.base=d.base c.point ∧ FingerTree.Code.read n.heap c.addr 3=some (.ptr (loc c.point))) ∧
      out.map Cell.addr=ns := by
  have dis : ∀ a∈ns,a∉retained.keys := by
    intro a ha hk
    simpa [removed a,ha] using Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hk)
  have ext : Extends retained m.heap := by
    intro a row h
    have no : a∉ns := fun ha => dis a ha (Finmap.mem_of_lookup_eq_some h)
    simpa [removed a,no] using h
  obtain ⟨xs,names,hd,pts,owners,input,data⟩ := decode m.heap retained d loc points nodes valid
  let raw : Memory := ⟨m.reg,m.heap⟩
  let init : Memory := ⟨Function.update (Function.update m.reg 0 (m.reg 2)) 1 .nil,m.heap⟩
  have setup := block blocks (b:=0) (dst:=1) (m:=raw) (n:=init) rfl rfl
  obtain ⟨n,go,head_,_,keys,chain,handles,frame⟩ := scan xs init retained
    (by simpa [init] using hd.symm) (by simp [init]) input (names ▸ unique) (names ▸ dis) ext data
  have len : xs.length=points.length := by simpa [cells] using congrArg List.length pts
  refine ⟨⟨n.regs,n.heap⟩,cells xs,⟨entry blocks 3,halt blocks (b:=3) rfl rfl n,?_⟩,?_,keys,
    by simpa [init,hd] using head_,chain,pts,?_,names⟩
  · exact (setup.then_ go).weaken (by simp [blocks,len];omega) (by simp [blocks,raw,init,Op.allocations,Store.size])
  · intro a row h
    apply Eq.trans (frame a (fun ha => dis a (names ▸ ha) (Finmap.mem_of_lookup_eq_some h)))
    exact ext a row h
  · intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    simpa [(owners e he).1] using And.intro (owners e he).2 (handles e he)

abbrev code := Link.thenCode SharedHandle.Creation.createCode (instruction blocks) (entry blocks 0)
abbrev start := Link.left (Fintype.card (Pos blocks)) SharedHandle.Creation.createStart
abbrev finish := Link.right (SharedHandle.Creation.prepare.length + HullRefresh.len SharedHandle.Creation.finishCode) (entry blocks 3)

/-- An actual evaluation of the compiled Create routine on the copied source
cells, including its output handles and its retained post-state. -/
def Created (retained : Memory) (I : Inputs) (loc : Point→ℕ) (A B : List Cell) : Prop :=
  ∃ (input : Memory) (result : CallResult SharedHandle.Creation.program.machine.State),
    input.regs 0=head A ∧ input.regs 1=head B ∧ Chain input.heap 1 A ∧ Chain input.heap 1 B ∧
    SharedHandle.Creation.program.evaluates ⟨SharedHandle.Creation.createStart,input.regs,input.heap⟩ result ∧
    result.output=I.visible.map loc ∧ retained=⟨result.state.reg,result.state.heap⟩

set_option maxRecDepth 8192 in
/-- Create the internal merger from caller-base chains and turn its output
into a chain for the parent, in one linked pointer-machine call. Every
retained merger row survives in the final heap with exactly its old fields. -/
theorem create_chain_framed (m : Memory) (d : Directory) (S T : Finset Point) (A B : List Cell)
    (left : JoinVisibility.HullList d m.heap S A) (right : JoinVisibility.HullList d m.heap T B)
    (lhs : m.regs 0 = head A) (rhs : m.regs 1 = head B) (distinct : (SharedHandle.Alignment.addresses A B).Nodup) :
    let I := inputsAt false S T
    ∃ (n : Memory) (out : List Cell) (retained : Memory) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
    ∃ call : (withCode code).Call ⟨start,m.regs,m.heap⟩ ⟨finish,n.regs,n.heap⟩,
      call.time ≤ 119*(A.length+B.length)+99 ∧ call.space ≤ m.heap.keys.card+2*(A.length+B.length)+3 ∧
      SharedHandle.Creation.Ready retained I dir l r A B es ∧ Extends retained.heap n.heap ∧
      n.regs 0 = head out ∧ JoinVisibility.HullList d n.heap (S ∪ T) out ∧
      (∀ c ∈ out, FingerTree.Code.read n.heap c.addr 3 = some (.ptr (SharedHandle.Alignment.locate es c.point))) ∧
      (∀ i row,m.heap.lookup i=some row → i∉SharedHandle.Alignment.addresses A B → retained.heap.lookup i=some row) ∧
      retained.heap.keys=insert dir (insert r (insert l m.heap.keys)) ∪ (es.map SharedHandle.Alignment.Item.addr).toFinset ∧
      (∀ i∈[dir,l,r]++es.map SharedHandle.Alignment.Item.addr,i∉m.heap.keys) ∧
      Created retained I (SharedHandle.Alignment.locate es) A B ∧ n.regs 9=.ptr dir ∧
      (∀q∈I.points,q∉I.visible →
        FingerTree.Code.read retained.heap (SharedHandle.Alignment.locate es q) 5=some .nil) ∧
      (∀ i∈out.map Cell.addr,i∉retained.heap.keys) ∧ ∀ i∉out.map Cell.addr,n.heap.lookup i=retained.heap.lookup i := by
  let I := inputsAt false S T
  have legal : I.Legal := by simp [I,inputsAt,Inputs.Legal]
  have same : ∀ c ∈ A ++ B, c.base = d.base c.point := fun c hc =>
    (List.mem_append.mp hc).elim (left.handles c) (right.handles c)
  obtain ⟨res,ev,dir,l,r,es,ready,output,time,peak,_,keys,core,kept,hidden⟩ :=
    SharedHandle.Creation.run_framed_clean m I legal A B lhs rhs left.chain right.chain distinct left.points right.points
  have receipt : Created ⟨res.state.reg,res.state.heap⟩ I (SharedHandle.Alignment.locate es) A B :=
    ⟨m,res,lhs,rhs,left.chain,right.chain,ev,output,rfl⟩
  obtain ⟨last,run,⟨ns,nodes,unique,post⟩,clock,space⟩ := ev
  let retained : Memory := ⟨res.state.reg,res.state.heap⟩
  let raw : Memory := ⟨last.reg,last.heap⟩
  let loc := SharedHandle.Alignment.locate es
  have lk (a : ℕ) : retained.heap.lookup a = if a ∈ ns then none else raw.heap.lookup a := by
    change res.state.heap.lookup a = _
    rw [post]; exact erased_lookup ..
  have dis : ∀ a ∈ ns, a ∉ retained.heap.keys := by
    intro a ha
    exact fun hk => by simpa [lk a,ha] using Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hk)
  have ext : Extends retained.heap raw.heap := by
    intro a row h
    have no : a ∉ ns := fun ha => dis a ha (Finmap.mem_of_lookup_eq_some h)
    simpa [lk a,no] using h
  rw [output] at nodes
  obtain ⟨xs,names,hd,points,owners,input,data⟩ := decode raw.heap retained.heap d loc I.visible nodes
    (fun _ hv => visible_payload ready d same hv)
  let init : Memory := ⟨Function.update (Function.update raw.regs 0 (raw.regs 2)) 1 .nil,raw.heap⟩
  have setup := block blocks (b:=0) (dst:=1) (m:=raw) (n:=init) rfl rfl
  have rawHead : head (cells xs) = raw.regs 2 := hd
  obtain ⟨n,work,saved,saved9,_,result,handles,frame⟩ := scan xs init retained.heap
    (by simp [init,rawHead]) (by simp [init]) input (names ▸ unique) (names ▸ dis) ext data
  have full := Link.sequence_runs (entry blocks 0) (Branch.trace_call run) (setup.then_ work) run.halted rfl rfl rfl
  have done_ : code finish = .halt := by
    rw [code,finish,Link.right_code,show instruction blocks (entry blocks 3) = .halt from halt blocks (b:=3) rfl rfl n]; rfl
  change Trace (withCode code) ⟨start,m.regs,m.heap⟩ ⟨finish,n.regs,n.heap⟩ _ _ at full
  obtain ⟨call,ht,hp⟩ := full.call done_
  have len : xs.length = I.visible.length := by simpa [cells] using congrArg List.length points
  have count := SharedHandle.Creation.visible_length I
  have lengthA : I.left.length = A.length := by simpa [I,inputsAt] using (congrArg List.length left.points).symm
  have lengthB : I.right.length = B.length := by simpa [I,inputsAt] using (congrArg List.length right.points).symm
  have final_le {M : PointerMachine} {a b : M.State} {t s} (w : Trace M a b t s) : b.heap.keys.card ≤ s := by
    induction w with
    | refl => exact le_rfl
    | step _ _ ih => exact ih.trans (le_max_right ..)
    | weaken _ _ hs ih => exact ih.trans hs
  have rawSize : last.heap.keys.card ≤ run.space := final_le (Branch.trace_call run)
  refine ⟨n,cells xs,retained,dir,l,r,es,call,?_,?_,ready,?_,by simpa [init,rawHead] using saved,
    ⟨result,points.trans (inputsAt_visible false S T),?_⟩,?_,kept,keys,core,receipt,?dir,hidden,?fresh,?old⟩
  case dir =>
    have root := ready.roots.current
    rw [post] at root
    exact saved9.trans root
  case fresh => exact fun i hi => dis i (names ▸ hi)
  case old =>
    intro i outside
    have no : i∉ns := by rwa [←names]
    exact (frame i outside).trans (by simp [lk i,no,init])
  · simp [blocks] at ht
    omega
  · simp [init,raw,blocks,Op.allocations] at hp
    omega
  · intro i row hi
    have no : i ∉ ids xs := fun h => dis i (names ▸ h) (Finmap.mem_of_lookup_eq_some hi)
    exact (frame i no).trans (ext i row hi)
  · intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    exact (owners e he).2
  · intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    simpa only [(owners e he).1] using handles e he

theorem create_chain (m : Memory) (d : Directory) (S T : Finset Point) (A B : List Cell)
    (left : JoinVisibility.HullList d m.heap S A) (right : JoinVisibility.HullList d m.heap T B)
    (lhs : m.regs 0 = head A) (rhs : m.regs 1 = head B) (distinct : (SharedHandle.Alignment.addresses A B).Nodup) :
    let I := inputsAt false S T
    ∃ (n : Memory) (out : List Cell) (retained : Memory) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
    ∃ call : (withCode code).Call ⟨start,m.regs,m.heap⟩ ⟨finish,n.regs,n.heap⟩,
      call.time ≤ 119*(A.length+B.length)+99 ∧ call.space ≤ m.heap.keys.card+2*(A.length+B.length)+3 ∧
      SharedHandle.Creation.Ready retained I dir l r A B es ∧ Extends retained.heap n.heap ∧
      n.regs 0 = head out ∧ JoinVisibility.HullList d n.heap (S ∪ T) out ∧
      ∀ c ∈ out, FingerTree.Code.read n.heap c.addr 3 = some (.ptr (SharedHandle.Alignment.locate es c.point)) := by
  obtain ⟨n,out,retained,dir,l,r,es,go,time,space,ready,ext,returned,hull,handles,_⟩ :=
    create_chain_framed m d S T A B left right lhs rhs distinct
  exact ⟨n,out,retained,dir,l,r,es,go,time,space,ready,ext,returned,hull,handles⟩

end DCH.JoinDelete.Physical.MergerOutput
